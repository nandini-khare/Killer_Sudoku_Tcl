#!/usr/bin/env tclsh
# Killer Sudoku with random puzzle generation. Run: wish killer_sudoku.tcl

proc rnd {n} { expr {int(rand()*$n)} }
proc shuffle {l} {
    for {set i [llength $l]} {$i > 1} {} {
        set j [rnd $i]; incr i -1
        set t [lindex $l $i]; lset l $i [lindex $l $j]; lset l $j $t
    }
    return $l
}
proc neighbours {c} {
    set r [expr {$c/9}]; set k [expr {$c%9}]; set out {}
    if {$r > 0} {lappend out [expr {$c-9}]}
    if {$r < 8} {lappend out [expr {$c+9}]}
    if {$k > 0} {lappend out [expr {$c-1}]}
    if {$k < 8} {lappend out [expr {$c+1}]}
    return $out
}
# Random solved grid: shuffle rows, columns and digits of a base pattern
proc solvedGrid {} {
    foreach v {rows cols} {
        set $v {}
        foreach b [shuffle {0 1 2}] {
            foreach i [shuffle {0 1 2}] { lappend $v [expr {$b*3+$i}] }
        }
    }
    set d [shuffle {1 2 3 4 5 6 7 8 9}]
    set g {}
    foreach r $rows { foreach c $cols {
        lappend g [lindex $d [expr {($r*3 + $r/3 + $c) % 9}]]
    } }
    return $g
}
# Grow connected cages of up to 3 cells with no repeated digit
proc makeCages {g} {
    set cages {}; set used [lrepeat 81 0]
    foreach start [shuffle [range 81]] {
        if {[lindex $used $start]} continue
        set cage [list $start]; lset used $start 1
        set want [expr {2 + [rnd 2]}]
        while {[llength $cage] < $want} {
            set opts {}
            set digits [lmap c $cage {lindex $g $c}]
            foreach c $cage { foreach n [neighbours $c] {
                if {![lindex $used $n] && [lindex $g $n] ni $digits} {lappend opts $n}
            } }
            if {![llength $opts]} break
            set n [lindex $opts [rnd [llength $opts]]]
            lappend cage $n; lset used $n 1
        }
        lappend cages $cage
    }
    return $cages
}
proc range {n} { for {set i 0} {$i < $n} {incr i} {lappend l $i}; return $l }
proc cageSum {g cage} {
    set s 0; foreach c $cage {incr s [lindex $g $c]}; return $s
}
# Table: (cells left, sum left) -> digit sets that can fill them
for {set m 0} {$m < 512} {incr m} {
    set n 0; set s 0
    for {set d 0} {$d < 9} {incr d} {
        if {$m & (1<<$d)} {incr n; incr s [expr {$d+1}]}
    }
    lappend combos($n,$s) $m
}
# Backtracking solver. Stops after 2 solutions or when the node limit is hit.
proc search {} {
    global grid rowU colU boxU cageOf cageU left need combos sols nodes
    if {[incr nodes] > 20000} {return 1}
    set best -1; set bestN 10
    for {set c 0} {$c < 81} {incr c} {
        if {[lindex $grid $c]} continue
        set r [expr {$c/9}]; set k [expr {$c%9}]; set b [expr {$r/3*3+$k/3}]
        set q [lindex $cageOf $c]; set u [lindex $cageU $q]
        set ok 0
        set key [lindex $left $q],[lindex $need $q]
        if {[info exists combos($key)]} {
            foreach m $combos($key) { if {!($m & $u)} {set ok [expr {$ok | $m}]} }
        }
        set ok [expr {$ok & ~([lindex $rowU $r]|[lindex $colU $k]|[lindex $boxU $b])}]
        set n 0; for {set x $ok} {$x} {set x [expr {$x & ($x-1)}]} {incr n}
        if {$n < $bestN} {set best $c; set bestN $n; set bestOk $ok}
        if {$n < 2} break
    }
    if {$best < 0} { lappend sols $grid; return [expr {[llength $sols] >= 2}] }
    set r [expr {$best/9}]; set k [expr {$best%9}]; set b [expr {$r/3*3+$k/3}]
    set q [lindex $cageOf $best]
    for {set d 1} {$d <= 9} {incr d} {
        set bit [expr {1<<($d-1)}]
        if {!($bestOk & $bit)} continue
        foreach {v i} [list rowU $r colU $k boxU $b cageU $q] {
            lset $v $i [expr {[lindex [set $v] $i] | $bit}]
        }
        lset grid $best $d
        lset left $q [expr {[lindex $left $q]-1}]
        lset need $q [expr {[lindex $need $q]-$d}]
        set stop [search]
        foreach {v i} [list rowU $r colU $k boxU $b cageU $q] {
            lset $v $i [expr {[lindex [set $v] $i] & ~$bit}]
        }
        lset grid $best 0
        lset left $q [expr {[lindex $left $q]+1}]
        lset need $q [expr {[lindex $need $q]+$d}]
        if {$stop} {return 1}
    }
    return 0
}
proc solve {g cages} {
    global grid rowU colU boxU cageOf cageU left need sols nodes
    set grid [lrepeat 81 0]; set cageOf $grid
    set rowU [lrepeat 9 0]; set colU $rowU; set boxU $rowU
    set cageU {}; set left {}; set need {}; set sols {}; set nodes 0
    set q 0
    foreach cage $cages {
        foreach c $cage {lset cageOf $c $q}
        lappend cageU 0; lappend left [llength $cage]
        lappend need [cageSum $g $cage]; incr q
    }
    search
}
# Split cages until exactly one solution remains
proc generate {} {
    global sols nodes
    set g [solvedGrid]; set cages [makeCages $g]
    while 1 {
        solve $g $cages
        if {$nodes <= 20000 && [llength $sols] == 1} {return [list $g $cages]}
        set diff {}
        foreach s $sols {
            foreach c [range 81] { if {[lindex $s $c] != [lindex $g $c]} {lappend diff $c} }
        }
        set targets {}
        set i 0
        foreach cage $cages {
            if {[llength $cage] > 1} {
                foreach c $cage { if {![llength $diff] || $c in $diff} {lappend targets $i; break} }
            }
            incr i
        }
        if {![llength $targets]} {set targets [lsearch -all -regexp $cages { }]}
        set i [lindex $targets [rnd [llength $targets]]]
        set cells [lindex $cages $i]
        set cages [lreplace $cages $i $i]
        foreach c $cells {lappend cages [list $c]}
    }
}

if {[info commands tk] eq ""} {
    set t [time {lassign [generate] g cages}]
    puts "cages=[llength $cages] solutions=[llength $sols] time=$t"
    return
}

# ---- GUI ----
set S 56; set sel 0; set noteMode 0
canvas .c -width [expr {9*$S+4}] -height [expr {9*$S+4}] -highlightthickness 0
frame .f
button .f.new -text "New puzzle" -command newGame
button .f.sol -text "Show solution" -command {set entry $answer; set msg ""; draw}
button .f.chk -text "Check" -command check
checkbutton .f.notes -text "Notes (N)" -variable noteMode
label .f.msg -textvariable msg
pack .f.new .f.sol .f.chk .f.notes .f.msg -side left -padx 4
pack .c .f -pady 4

proc newGame {} {
    global answer cages entry msg color notes
    set msg "Generating..."; update
    lassign [generate] answer cages
    set entry [lrepeat 81 0]; set notes [lrepeat 81 {}]; set msg ""
    # colour cages so that neighbours differ
    array unset color; array set owner {}
    set i 0
    foreach cage $cages { foreach c $cage {set owner($c) $i}; incr i }
    set i 0
    foreach cage $cages {
        set taken {}
        foreach c $cage { foreach n [neighbours $c] {
            if {[info exists color($owner($n))]} {lappend taken $color($owner($n))}
        } }
        set k 0; while {$k in $taken} {incr k}
        set color($i) $k; incr i
    }
    draw
}
proc draw {} {
    global S sel cages entry answer color notes
    .c delete all
    set pal {#ffd6d6 #d6e9ff #dcf5d0 #fff3c4 #ead9ff #ffe0c2 #d0f4f4}
    set i 0
    foreach cage $cages {
        foreach c $cage {
            set x [expr {$c%9*$S+2}]; set y [expr {$c/9*$S+2}]
            .c create rectangle $x $y [expr {$x+$S}] [expr {$y+$S}] \
                -fill [lindex $pal $color($i)] -outline gray60
        }
        set first [tcl::mathfunc::min {*}$cage]
        .c create text [expr {$first%9*$S+6}] [expr {$first/9*$S+5}] -anchor nw \
            -text [cageSum $answer $cage] -font {Helvetica 9} -fill black
        incr i
    }
    for {set c 0} {$c < 81} {incr c} {
        set v [lindex $entry $c]
        if {$v} {
            .c create text [expr {$c%9*$S+2+$S/2}] [expr {$c/9*$S+2+$S/2}] \
                -text $v -font {Helvetica 20} -fill black
        } else {
            # pencil marks, laid out 3x3 below the cage sum
            foreach d [lindex $notes $c] {
                set nx [expr {$c%9*$S+2 + 12 + ($d-1)%3*16}]
                set ny [expr {$c/9*$S+2 + 22 + ($d-1)/3*13}]
                .c create text $nx $ny -text $d -font {Helvetica 8} -fill gray25
            }
        }
    }
    for {set i 0} {$i <= 9} {incr i 3} {
        set p [expr {$i*$S+2}]; set e [expr {9*$S+2}]
        .c create line $p 2 $p $e -width 3
        .c create line 2 $p $e $p -width 3
    }
    set x [expr {$sel%9*$S+4}]; set y [expr {$sel/9*$S+4}]
    .c create rectangle $x $y [expr {$x+$S-4}] [expr {$y+$S-4}] -outline blue -width 3
}
proc check {} {
    global entry answer msg
    set wrong 0; set empty 0
    foreach e $entry a $answer {
        if {!$e} {incr empty} elseif {$e != $a} {incr wrong}
    }
    set msg [expr {$wrong+$empty ? "$wrong wrong, $empty empty" : "Solved!"}]
}
bind .c <Button-1> {
    set sel [expr {min(8,%y/$S)*9 + min(8,%x/$S)}]; draw
}
# Type a digit: final answer, or toggle a pencil mark in notes mode
proc typeDigit {d} {
    global entry notes sel noteMode
    if {!$noteMode} { lset entry $sel $d; return }
    if {[lindex $entry $sel]} return
    set m [lindex $notes $sel]
    set i [lsearch -exact $m $d]
    if {$i < 0} {lappend m $d} else {set m [lreplace $m $i $i]}
    lset notes $sel $m
}
# Clear the final answer first; if there is none, clear the pencil marks
proc erase {} {
    global entry notes sel
    if {[lindex $entry $sel]} {lset entry $sel 0} else {lset notes $sel {}}
}
bind . <Key> {
    if {[string match {[1-9]} %A]} {
        typeDigit %A
    } elseif {"%K" in {n N}} {
        set noteMode [expr {!$noteMode}]
    } elseif {"%K" in {BackSpace Delete 0}} {
        erase
    } else {
        set step [string map {Left -1 Right 1 Up -9 Down 9} %K]
        if {[string is integer -strict $step]} {set sel [expr {($sel+$step+81)%81}]}
    }
    draw
}
newGame

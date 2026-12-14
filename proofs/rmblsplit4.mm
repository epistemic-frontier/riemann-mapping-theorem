${
  $d t z $.
  $d t F $.
  $d t A $.
  $d t R $.
  $d t X $.
  $d t Y $.
  $d z X $.
  $d z Y $.
  $d z R $.
  rmblcc.1 $e |- ( ph -> X e. RR ) $.
  rmblcc.2 $e |- ( ph -> Y e. RR ) $.
  rmblcc.3 $e |- ( ph -> R e. RR+ ) $.
  rmblcc.4 $e |- ( ph -> F e. ( A -cn-> CC ) ) $.
  rmblcc.5 $e |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( X [,] ( X + R ) ) /\ (
    Im ` z ) e. ( Y [,] ( Y + R ) ) ) } C_ A ) $.
  $( The oriented integral of a continuous function around a closed square is
    complex. $)
  rmblcc $p |- ( ph -> ( ( S. ( X [,] ( X + R ) ) ( F ` ( t + ( _i x. Y ) ) )
    _d t - S. ( X [,] ( X + R ) ) ( F ` ( t + ( _i x. ( Y + R ) ) ) ) _d t ) +
    ( _i x. ( S. ( Y [,] ( Y + R ) ) ( F ` ( ( X + R ) + ( _i x. t ) ) ) _d t
    - S. ( Y [,] ( Y + R ) ) ( F ` ( X + ( _i x. t ) ) ) _d t ) ) ) e. CC ) $=
    wph vt cX cX cR caddc co cicc co vt cv ci cY cmul co caddc co cF cfv citg
      vt cX cX cR caddc co cicc co vt cv ci cY cR caddc co cmul co caddc co cF
      cfv citg vt cY cY cR caddc co cicc co cX cR caddc co ci vt cv cmul co
      caddc co cF cfv citg vt cY cY cR caddc co cicc co cX ci vt cv cmul co
      caddc co cF cfv citg wph vz vt cA cR cF cX cY rmblcc.1 rmblcc.2 rmblcc.3
      rmblcc.4 rmblcc.5 rmexint1 wph vz vt cA cR cF cX cY rmblcc.1 rmblcc.2
      rmblcc.3 rmblcc.4 rmblcc.5 rmexint2 wph vz vt cA cR cF cX cY rmblcc.1
      rmblcc.2 rmblcc.3 rmblcc.4 rmblcc.5 rmexint3 wph vz vt cA cR cF cX cY
      rmblcc.1 rmblcc.2 rmblcc.3 rmblcc.4 rmblcc.5 rmexint4 rmblor $.
$}

${
  $d t z $.
  $d t F $.
  $d t A $.
  $d t R $.
  $d t X $.
  $d t Y $.
  $d z X $.
  $d z Y $.
  $d z R $.
  rmblinner.1 $e |- ( ph -> X e. RR ) $.
  rmblinner.2 $e |- ( ph -> Y e. RR ) $.
  rmblinner.3 $e |- ( ph -> R e. RR+ ) $.
  rmblinner.4 $e |- ( ph -> F e. ( A -cn-> CC ) ) $.
  rmblinner.5 $e |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( X [,] ( X + ( R / 2
    ) ) ) /\ ( Im ` z ) e. ( Y [,] ( Y + ( R / 2 ) ) ) ) } C_ A ) $.
  rmblinner.6 $e |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( ( X + ( R / 2 ) )
    [,] ( ( X + ( R / 2 ) ) + ( R / 2 ) ) ) /\ ( Im ` z ) e. ( Y [,] ( Y + ( R
    / 2 ) ) ) ) } C_ A ) $.
  rmblinner.7 $e |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( X [,] ( X + ( R / 2
    ) ) ) /\ ( Im ` z ) e. ( ( Y + ( R / 2 ) ) [,] ( ( Y + ( R / 2 ) ) + ( R /
    2 ) ) ) ) } C_ A ) $.
  rmblinner.8 $e |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( ( X + ( R / 2 ) )
    [,] ( ( X + ( R / 2 ) ) + ( R / 2 ) ) ) /\ ( Im ` z ) e. ( ( Y + ( R / 2 )
    ) [,] ( ( Y + ( R / 2 ) ) + ( R / 2 ) ) ) ) } C_ A ) $.
  $( All interior edges of a subdivision into four squares have equal
    integrals and opposite orientations. $)
  rmblinner $p |- ( ph -> ( ( ( ( S. ( X [,] ( X + ( R / 2 ) ) ) ( F ` ( t + (
    _i x. Y ) ) ) _d t - S. ( X [,] ( X + ( R / 2 ) ) ) ( F ` ( t + ( _i x. (
    Y + ( R / 2 ) ) ) ) ) _d t ) + ( _i x. ( S. ( Y [,] ( Y + ( R / 2 ) ) ) (
    F ` ( ( X + ( R / 2 ) ) + ( _i x. t ) ) ) _d t - S. ( Y [,] ( Y + ( R / 2
    ) ) ) ( F ` ( X + ( _i x. t ) ) ) _d t ) ) ) + ( ( S. ( ( X + ( R / 2 ) )
    [,] ( ( X + ( R / 2 ) ) + ( R / 2 ) ) ) ( F ` ( t + ( _i x. Y ) ) ) _d t -
    S. ( ( X + ( R / 2 ) ) [,] ( ( X + ( R / 2 ) ) + ( R / 2 ) ) ) ( F ` ( t +
    ( _i x. ( Y + ( R / 2 ) ) ) ) ) _d t ) + ( _i x. ( S. ( Y [,] ( Y + ( R /
    2 ) ) ) ( F ` ( ( ( X + ( R / 2 ) ) + ( R / 2 ) ) + ( _i x. t ) ) ) _d t -
    S. ( Y [,] ( Y + ( R / 2 ) ) ) ( F ` ( ( X + ( R / 2 ) ) + ( _i x. t ) ) )
    _d t ) ) ) ) + ( ( ( S. ( X [,] ( X + ( R / 2 ) ) ) ( F ` ( t + ( _i x. (
    Y + ( R / 2 ) ) ) ) ) _d t - S. ( X [,] ( X + ( R / 2 ) ) ) ( F ` ( t + (
    _i x. ( ( Y + ( R / 2 ) ) + ( R / 2 ) ) ) ) ) _d t ) + ( _i x. ( S. ( ( Y
    + ( R / 2 ) ) [,] ( ( Y + ( R / 2 ) ) + ( R / 2 ) ) ) ( F ` ( ( X + ( R /
    2 ) ) + ( _i x. t ) ) ) _d t - S. ( ( Y + ( R / 2 ) ) [,] ( ( Y + ( R / 2
    ) ) + ( R / 2 ) ) ) ( F ` ( X + ( _i x. t ) ) ) _d t ) ) ) + ( ( S. ( ( X
    + ( R / 2 ) ) [,] ( ( X + ( R / 2 ) ) + ( R / 2 ) ) ) ( F ` ( t + ( _i x.
    ( Y + ( R / 2 ) ) ) ) ) _d t - S. ( ( X + ( R / 2 ) ) [,] ( ( X + ( R / 2
    ) ) + ( R / 2 ) ) ) ( F ` ( t + ( _i x. ( ( Y + ( R / 2 ) ) + ( R / 2 ) )
    ) ) ) _d t ) + ( _i x. ( S. ( ( Y + ( R / 2 ) ) [,] ( ( Y + ( R / 2 ) ) +
    ( R / 2 ) ) ) ( F ` ( ( ( X + ( R / 2 ) ) + ( R / 2 ) ) + ( _i x. t ) ) )
    _d t - S. ( ( Y + ( R / 2 ) ) [,] ( ( Y + ( R / 2 ) ) + ( R / 2 ) ) ) ( F
    ` ( ( X + ( R / 2 ) ) + ( _i x. t ) ) ) _d t ) ) ) ) ) = ( ( ( S. ( X [,]
    ( X + ( R / 2 ) ) ) ( F ` ( t + ( _i x. Y ) ) ) _d t + S. ( ( X + ( R / 2
    ) ) [,] ( ( X + ( R / 2 ) ) + ( R / 2 ) ) ) ( F ` ( t + ( _i x. Y ) ) ) _d
    t ) - ( S. ( X [,] ( X + ( R / 2 ) ) ) ( F ` ( t + ( _i x. ( ( Y + ( R / 2
    ) ) + ( R / 2 ) ) ) ) ) _d t + S. ( ( X + ( R / 2 ) ) [,] ( ( X + ( R / 2
    ) ) + ( R / 2 ) ) ) ( F ` ( t + ( _i x. ( ( Y + ( R / 2 ) ) + ( R / 2 ) )
    ) ) ) _d t ) ) + ( _i x. ( ( S. ( Y [,] ( Y + ( R / 2 ) ) ) ( F ` ( ( ( X
    + ( R / 2 ) ) + ( R / 2 ) ) + ( _i x. t ) ) ) _d t + S. ( ( Y + ( R / 2 )
    ) [,] ( ( Y + ( R / 2 ) ) + ( R / 2 ) ) ) ( F ` ( ( ( X + ( R / 2 ) ) + (
    R / 2 ) ) + ( _i x. t ) ) ) _d t ) - ( S. ( Y [,] ( Y + ( R / 2 ) ) ) ( F
    ` ( X + ( _i x. t ) ) ) _d t + S. ( ( Y + ( R / 2 ) ) [,] ( ( Y + ( R / 2
    ) ) + ( R / 2 ) ) ) ( F ` ( X + ( _i x. t ) ) ) _d t ) ) ) ) ) $=
    wph vt cX cX cR c2 cdiv co caddc co cicc co vt cv ci cY cmul co caddc co
      cF cfv citg vt cX cR c2 cdiv co caddc co cX cR c2 cdiv co caddc co cR c2
      cdiv co caddc co cicc co vt cv ci cY cmul co caddc co cF cfv citg vt cX
      cX cR c2 cdiv co caddc co cicc co vt cv ci cY cR c2 cdiv co caddc co
      cmul co caddc co cF cfv citg vt cX cR c2 cdiv co caddc co cX cR c2 cdiv
      co caddc co cR c2 cdiv co caddc co cicc co vt cv ci cY cR c2 cdiv co
      caddc co cmul co caddc co cF cfv citg vt cX cX cR c2 cdiv co caddc co
      cicc co vt cv ci cY cR c2 cdiv co caddc co cR c2 cdiv co caddc co cmul
      co caddc co cF cfv citg vt cX cR c2 cdiv co caddc co cX cR c2 cdiv co
      caddc co cR c2 cdiv co caddc co cicc co vt cv ci cY cR c2 cdiv co caddc
      co cR c2 cdiv co caddc co cmul co caddc co cF cfv citg vt cY cY cR c2
      cdiv co caddc co cicc co cX ci vt cv cmul co caddc co cF cfv citg vt cY
      cR c2 cdiv co caddc co cY cR c2 cdiv co caddc co cR c2 cdiv co caddc co
      cicc co cX ci vt cv cmul co caddc co cF cfv citg vt cY cY cR c2 cdiv co
      caddc co cicc co cX cR c2 cdiv co caddc co ci vt cv cmul co caddc co cF
      cfv citg vt cY cR c2 cdiv co caddc co cY cR c2 cdiv co caddc co cR c2
      cdiv co caddc co cicc co cX cR c2 cdiv co caddc co ci vt cv cmul co
      caddc co cF cfv citg vt cY cY cR c2 cdiv co caddc co cicc co cX cR c2
      cdiv co caddc co cR c2 cdiv co caddc co ci vt cv cmul co caddc co cF cfv
      citg vt cY cR c2 cdiv co caddc co cY cR c2 cdiv co caddc co cR c2 cdiv
      co caddc co cicc co cX cR c2 cdiv co caddc co cR c2 cdiv co caddc co ci
      vt cv cmul co caddc co cF cfv citg wph vz vt cA cR c2 cdiv co cF cX cY
      rmblinner.1 rmblinner.2 wph cR c2 rmblinner.3 c2 crp wcel wph 2rp a1i
      rpdivcld rmblinner.4 rmblinner.5 rmexint1 wph vz vt cA cR c2 cdiv co cF
      cX cR c2 cdiv co caddc co cY wph cR cX rmblinner.1 rmblinner.3 rmblmid
      rmblinner.2 wph cR c2 rmblinner.3 c2 crp wcel wph 2rp a1i rpdivcld
      rmblinner.4 rmblinner.6 rmexint1 wph vz vt cA cR c2 cdiv co cF cX cY cR
      c2 cdiv co caddc co rmblinner.1 wph cR cY rmblinner.2 rmblinner.3
      rmblmid wph cR c2 rmblinner.3 c2 crp wcel wph 2rp a1i rpdivcld
      rmblinner.4 rmblinner.7 rmexint1 wph vz vt cA cR c2 cdiv co cF cX cR c2
      cdiv co caddc co cY cR c2 cdiv co caddc co wph cR cX rmblinner.1
      rmblinner.3 rmblmid wph cR cY rmblinner.2 rmblinner.3 rmblmid wph cR c2
      rmblinner.3 c2 crp wcel wph 2rp a1i rpdivcld rmblinner.4 rmblinner.8
      rmexint1 wph vz vt cA cR c2 cdiv co cF cX cY cR c2 cdiv co caddc co
      rmblinner.1 wph cR cY rmblinner.2 rmblinner.3 rmblmid wph cR c2
      rmblinner.3 c2 crp wcel wph 2rp a1i rpdivcld rmblinner.4 rmblinner.7
      rmexint2 wph vz vt cA cR c2 cdiv co cF cX cR c2 cdiv co caddc co cY cR
      c2 cdiv co caddc co wph cR cX rmblinner.1 rmblinner.3 rmblmid wph cR cY
      rmblinner.2 rmblinner.3 rmblmid wph cR c2 rmblinner.3 c2 crp wcel wph
      2rp a1i rpdivcld rmblinner.4 rmblinner.8 rmexint2 wph vz vt cA cR c2
      cdiv co cF cX cY rmblinner.1 rmblinner.2 wph cR c2 rmblinner.3 c2 crp
      wcel wph 2rp a1i rpdivcld rmblinner.4 rmblinner.5 rmexint4 wph vz vt cA
      cR c2 cdiv co cF cX cY cR c2 cdiv co caddc co rmblinner.1 wph cR cY
      rmblinner.2 rmblinner.3 rmblmid wph cR c2 rmblinner.3 c2 crp wcel wph
      2rp a1i rpdivcld rmblinner.4 rmblinner.7 rmexint4 wph vz vt cA cR c2
      cdiv co cF cX cY rmblinner.1 rmblinner.2 wph cR c2 rmblinner.3 c2 crp
      wcel wph 2rp a1i rpdivcld rmblinner.4 rmblinner.5 rmexint3 wph vz vt cA
      cR c2 cdiv co cF cX cY cR c2 cdiv co caddc co rmblinner.1 wph cR cY
      rmblinner.2 rmblinner.3 rmblmid wph cR c2 rmblinner.3 c2 crp wcel wph
      2rp a1i rpdivcld rmblinner.4 rmblinner.7 rmexint3 wph vz vt cA cR c2
      cdiv co cF cX cR c2 cdiv co caddc co cY wph cR cX rmblinner.1
      rmblinner.3 rmblmid rmblinner.2 wph cR c2 rmblinner.3 c2 crp wcel wph
      2rp a1i rpdivcld rmblinner.4 rmblinner.6 rmexint3 wph vz vt cA cR c2
      cdiv co cF cX cR c2 cdiv co caddc co cY cR c2 cdiv co caddc co wph cR cX
      rmblinner.1 rmblinner.3 rmblmid wph cR cY rmblinner.2 rmblinner.3
      rmblmid wph cR c2 rmblinner.3 c2 crp wcel wph 2rp a1i rpdivcld
      rmblinner.4 rmblinner.8 rmexint3 rmblquad $.
$}

${
  $d t z $.
  $d t F $.
  $d t A $.
  $d t R $.
  $d t X $.
  $d t Y $.
  $d z X $.
  $d z Y $.
  $d z R $.
  $d t ph $.
  rmblouter.1 $e |- ( ph -> X e. RR ) $.
  rmblouter.2 $e |- ( ph -> Y e. RR ) $.
  rmblouter.3 $e |- ( ph -> R e. RR+ ) $.
  rmblouter.4 $e |- ( ph -> F e. ( A -cn-> CC ) ) $.
  rmblouter.5 $e |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( X [,] ( X + ( R / 2
    ) ) ) /\ ( Im ` z ) e. ( Y [,] ( Y + ( R / 2 ) ) ) ) } C_ A ) $.
  rmblouter.6 $e |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( ( X + ( R / 2 ) )
    [,] ( ( X + ( R / 2 ) ) + ( R / 2 ) ) ) /\ ( Im ` z ) e. ( Y [,] ( Y + ( R
    / 2 ) ) ) ) } C_ A ) $.
  rmblouter.7 $e |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( X [,] ( X + ( R / 2
    ) ) ) /\ ( Im ` z ) e. ( ( Y + ( R / 2 ) ) [,] ( ( Y + ( R / 2 ) ) + ( R /
    2 ) ) ) ) } C_ A ) $.
  rmblouter.8 $e |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( ( X + ( R / 2 ) )
    [,] ( ( X + ( R / 2 ) ) + ( R / 2 ) ) ) /\ ( Im ` z ) e. ( ( Y + ( R / 2 )
    ) [,] ( ( Y + ( R / 2 ) ) + ( R / 2 ) ) ) ) } C_ A ) $.
  $( Split each of the four exterior integrals at its midpoint. $)
  rmblouter $p |- ( ph -> ( ( S. ( X [,] ( X + R ) ) ( F ` ( t + ( _i x. Y ) )
    ) _d t - S. ( X [,] ( X + R ) ) ( F ` ( t + ( _i x. ( Y + R ) ) ) ) _d t )
    + ( _i x. ( S. ( Y [,] ( Y + R ) ) ( F ` ( ( X + R ) + ( _i x. t ) ) ) _d
    t - S. ( Y [,] ( Y + R ) ) ( F ` ( X + ( _i x. t ) ) ) _d t ) ) ) = ( ( (
    S. ( X [,] ( X + ( R / 2 ) ) ) ( F ` ( t + ( _i x. Y ) ) ) _d t + S. ( ( X
    + ( R / 2 ) ) [,] ( ( X + ( R / 2 ) ) + ( R / 2 ) ) ) ( F ` ( t + ( _i x.
    Y ) ) ) _d t ) - ( S. ( X [,] ( X + ( R / 2 ) ) ) ( F ` ( t + ( _i x. ( (
    Y + ( R / 2 ) ) + ( R / 2 ) ) ) ) ) _d t + S. ( ( X + ( R / 2 ) ) [,] ( (
    X + ( R / 2 ) ) + ( R / 2 ) ) ) ( F ` ( t + ( _i x. ( ( Y + ( R / 2 ) ) +
    ( R / 2 ) ) ) ) ) _d t ) ) + ( _i x. ( ( S. ( Y [,] ( Y + ( R / 2 ) ) ) (
    F ` ( ( ( X + ( R / 2 ) ) + ( R / 2 ) ) + ( _i x. t ) ) ) _d t + S. ( ( Y
    + ( R / 2 ) ) [,] ( ( Y + ( R / 2 ) ) + ( R / 2 ) ) ) ( F ` ( ( ( X + ( R
    / 2 ) ) + ( R / 2 ) ) + ( _i x. t ) ) ) _d t ) - ( S. ( Y [,] ( Y + ( R /
    2 ) ) ) ( F ` ( X + ( _i x. t ) ) ) _d t + S. ( ( Y + ( R / 2 ) ) [,] ( (
    Y + ( R / 2 ) ) + ( R / 2 ) ) ) ( F ` ( X + ( _i x. t ) ) ) _d t ) ) ) ) )
    $=
    wph vt cX cX cR caddc co cicc co vt cv ci cY cmul co caddc co cF cfv citg
      vt cX cX cR caddc co cicc co vt cv ci cY cR caddc co cmul co caddc co cF
      cfv citg vt cY cY cR caddc co cicc co cX cR caddc co ci vt cv cmul co
      caddc co cF cfv citg vt cY cY cR caddc co cicc co cX ci vt cv cmul co
      caddc co cF cfv citg vt cX cX cR c2 cdiv co caddc co cicc co vt cv ci cY
      cmul co caddc co cF cfv citg vt cX cR c2 cdiv co caddc co cX cR c2 cdiv
      co caddc co cR c2 cdiv co caddc co cicc co vt cv ci cY cmul co caddc co
      cF cfv citg caddc co vt cX cX cR c2 cdiv co caddc co cicc co vt cv ci cY
      cR c2 cdiv co caddc co cR c2 cdiv co caddc co cmul co caddc co cF cfv
      citg vt cX cR c2 cdiv co caddc co cX cR c2 cdiv co caddc co cR c2 cdiv
      co caddc co cicc co vt cv ci cY cR c2 cdiv co caddc co cR c2 cdiv co
      caddc co cmul co caddc co cF cfv citg caddc co vt cY cY cR c2 cdiv co
      caddc co cicc co cX cR c2 cdiv co caddc co cR c2 cdiv co caddc co ci vt
      cv cmul co caddc co cF cfv citg vt cY cR c2 cdiv co caddc co cY cR c2
      cdiv co caddc co cR c2 cdiv co caddc co cicc co cX cR c2 cdiv co caddc
      co cR c2 cdiv co caddc co ci vt cv cmul co caddc co cF cfv citg caddc co
      vt cY cY cR c2 cdiv co caddc co cicc co cX ci vt cv cmul co caddc co cF
      cfv citg vt cY cR c2 cdiv co caddc co cY cR c2 cdiv co caddc co cR c2
      cdiv co caddc co cicc co cX ci vt cv cmul co caddc co cF cfv citg caddc
      co wph vt cR cF cX vt cv ci cY cmul co caddc co rmblouter.1 rmblouter.3
      wph vz vt cA cR c2 cdiv co cF cX cY rmblouter.1 rmblouter.2 wph cR c2
      rmblouter.3 c2 crp wcel wph 2rp a1i rpdivcld rmblouter.4 rmblouter.5
      rmexedge1 wph vz vt cA cR c2 cdiv co cF cX cR c2 cdiv co caddc co cY wph
      cR cX rmblouter.1 rmblouter.3 rmblmid rmblouter.2 wph cR c2 rmblouter.3
      c2 crp wcel wph 2rp a1i rpdivcld rmblouter.4 rmblouter.6 rmexedge1
      rmblcut wph vt cX cX cR caddc co cicc co vt cv ci cY cR c2 cdiv co caddc
      co cR c2 cdiv co caddc co cmul co caddc co cF cfv citg vt cX cX cR caddc
      co cicc co vt cv ci cY cR caddc co cmul co caddc co cF cfv citg vt cX cX
      cR c2 cdiv co caddc co cicc co vt cv ci cY cR c2 cdiv co caddc co cR c2
      cdiv co caddc co cmul co caddc co cF cfv citg vt cX cR c2 cdiv co caddc
      co cX cR c2 cdiv co caddc co cR c2 cdiv co caddc co cicc co vt cv ci cY
      cR c2 cdiv co caddc co cR c2 cdiv co caddc co cmul co caddc co cF cfv
      citg caddc co wph cY cR c2 cdiv co caddc co cR c2 cdiv co caddc co cY cR
      caddc co wceq vt cX cX cR caddc co cicc co vt cv ci cY cR c2 cdiv co
      caddc co cR c2 cdiv co caddc co cmul co caddc co cF cfv citg vt cX cX cR
      caddc co cicc co vt cv ci cY cR caddc co cmul co caddc co cF cfv citg
      wceq wph cR cY rmblouter.2 rmblouter.3 rmblend vt cY cR c2 cdiv co caddc
      co cR c2 cdiv co caddc co cY cR caddc co cR cF cX rmblheq syl wph vt cR
      cF cX vt cv ci cY cR c2 cdiv co caddc co cR c2 cdiv co caddc co cmul co
      caddc co rmblouter.1 rmblouter.3 wph vz vt cA cR c2 cdiv co cF cX cY cR
      c2 cdiv co caddc co rmblouter.1 wph cR cY rmblouter.2 rmblouter.3
      rmblmid wph cR c2 rmblouter.3 c2 crp wcel wph 2rp a1i rpdivcld
      rmblouter.4 rmblouter.7 rmexedge2 wph vz vt cA cR c2 cdiv co cF cX cR c2
      cdiv co caddc co cY cR c2 cdiv co caddc co wph cR cX rmblouter.1
      rmblouter.3 rmblmid wph cR cY rmblouter.2 rmblouter.3 rmblmid wph cR c2
      rmblouter.3 c2 crp wcel wph 2rp a1i rpdivcld rmblouter.4 rmblouter.8
      rmexedge2 rmblcut eqtr3d wph vt cY cY cR caddc co cicc co cX cR c2 cdiv
      co caddc co cR c2 cdiv co caddc co ci vt cv cmul co caddc co cF cfv citg
      vt cY cY cR caddc co cicc co cX cR caddc co ci vt cv cmul co caddc co cF
      cfv citg vt cY cY cR c2 cdiv co caddc co cicc co cX cR c2 cdiv co caddc
      co cR c2 cdiv co caddc co ci vt cv cmul co caddc co cF cfv citg vt cY cR
      c2 cdiv co caddc co cY cR c2 cdiv co caddc co cR c2 cdiv co caddc co
      cicc co cX cR c2 cdiv co caddc co cR c2 cdiv co caddc co ci vt cv cmul
      co caddc co cF cfv citg caddc co wph cX cR c2 cdiv co caddc co cR c2
      cdiv co caddc co cX cR caddc co wceq vt cY cY cR caddc co cicc co cX cR
      c2 cdiv co caddc co cR c2 cdiv co caddc co ci vt cv cmul co caddc co cF
      cfv citg vt cY cY cR caddc co cicc co cX cR caddc co ci vt cv cmul co
      caddc co cF cfv citg wceq wph cR cX rmblouter.1 rmblouter.3 rmblend vt
      cX cR c2 cdiv co caddc co cR c2 cdiv co caddc co cX cR caddc co cR cF cY
      rmblveq syl wph vt cR cF cY cX cR c2 cdiv co caddc co cR c2 cdiv co
      caddc co ci vt cv cmul co caddc co rmblouter.2 rmblouter.3 wph vz vt cA
      cR c2 cdiv co cF cX cR c2 cdiv co caddc co cY wph cR cX rmblouter.1
      rmblouter.3 rmblmid rmblouter.2 wph cR c2 rmblouter.3 c2 crp wcel wph
      2rp a1i rpdivcld rmblouter.4 rmblouter.6 rmexedge3 wph vz vt cA cR c2
      cdiv co cF cX cR c2 cdiv co caddc co cY cR c2 cdiv co caddc co wph cR cX
      rmblouter.1 rmblouter.3 rmblmid wph cR cY rmblouter.2 rmblouter.3
      rmblmid wph cR c2 rmblouter.3 c2 crp wcel wph 2rp a1i rpdivcld
      rmblouter.4 rmblouter.8 rmexedge3 rmblcut eqtr3d wph vt cR cF cY cX ci
      vt cv cmul co caddc co rmblouter.2 rmblouter.3 wph vz vt cA cR c2 cdiv
      co cF cX cY rmblouter.1 rmblouter.2 wph cR c2 rmblouter.3 c2 crp wcel
      wph 2rp a1i rpdivcld rmblouter.4 rmblouter.5 rmexedge4 wph vz vt cA cR
      c2 cdiv co cF cX cY cR c2 cdiv co caddc co rmblouter.1 wph cR cY
      rmblouter.2 rmblouter.3 rmblmid wph cR c2 rmblouter.3 c2 crp wcel wph
      2rp a1i rpdivcld rmblouter.4 rmblouter.7 rmexedge4 rmblcut rmbloreq $.
$}

${
  $d t z $.
  $d t F $.
  $d t A $.
  $d t R $.
  $d t X $.
  $d t Y $.
  $d z X $.
  $d z Y $.
  $d z R $.
  rmblouterd.1 $e |- ( ph -> X e. RR ) $.
  rmblouterd.2 $e |- ( ph -> Y e. RR ) $.
  rmblouterd.3 $e |- ( ph -> R e. RR+ ) $.
  rmblouterd.4 $e |- ( ph -> F e. ( A -cn-> CC ) ) $.
  rmblouterd.5 $e |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( X [,] ( X + ( R / 2
    ) ) ) /\ ( Im ` z ) e. ( Y [,] ( Y + ( R / 2 ) ) ) ) } C_ A ) $.
  rmblouterd.6 $e |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( ( X + ( R / 2 ) )
    [,] ( ( X + ( R / 2 ) ) + ( R / 2 ) ) ) /\ ( Im ` z ) e. ( Y [,] ( Y + ( R
    / 2 ) ) ) ) } C_ A ) $.
  rmblouterd.7 $e |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( X [,] ( X + ( R / 2
    ) ) ) /\ ( Im ` z ) e. ( ( Y + ( R / 2 ) ) [,] ( ( Y + ( R / 2 ) ) + ( R /
    2 ) ) ) ) } C_ A ) $.
  rmblouterd.8 $e |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( ( X + ( R / 2 ) )
    [,] ( ( X + ( R / 2 ) ) + ( R / 2 ) ) ) /\ ( Im ` z ) e. ( ( Y + ( R / 2 )
    ) [,] ( ( Y + ( R / 2 ) ) + ( R / 2 ) ) ) ) } C_ A ) $.
  $( The midpoint decomposition is valid even if the outer antecedent contains
    the name of the integration variable. $)
  rmblouterd $p |- ( ph -> ( ( S. ( X [,] ( X + R ) ) ( F ` ( t + ( _i x. Y )
    ) ) _d t - S. ( X [,] ( X + R ) ) ( F ` ( t + ( _i x. ( Y + R ) ) ) ) _d t
    ) + ( _i x. ( S. ( Y [,] ( Y + R ) ) ( F ` ( ( X + R ) + ( _i x. t ) ) )
    _d t - S. ( Y [,] ( Y + R ) ) ( F ` ( X + ( _i x. t ) ) ) _d t ) ) ) = ( (
    ( S. ( X [,] ( X + ( R / 2 ) ) ) ( F ` ( t + ( _i x. Y ) ) ) _d t + S. ( (
    X + ( R / 2 ) ) [,] ( ( X + ( R / 2 ) ) + ( R / 2 ) ) ) ( F ` ( t + ( _i
    x. Y ) ) ) _d t ) - ( S. ( X [,] ( X + ( R / 2 ) ) ) ( F ` ( t + ( _i x. (
    ( Y + ( R / 2 ) ) + ( R / 2 ) ) ) ) ) _d t + S. ( ( X + ( R / 2 ) ) [,] (
    ( X + ( R / 2 ) ) + ( R / 2 ) ) ) ( F ` ( t + ( _i x. ( ( Y + ( R / 2 ) )
    + ( R / 2 ) ) ) ) ) _d t ) ) + ( _i x. ( ( S. ( Y [,] ( Y + ( R / 2 ) ) )
    ( F ` ( ( ( X + ( R / 2 ) ) + ( R / 2 ) ) + ( _i x. t ) ) ) _d t + S. ( (
    Y + ( R / 2 ) ) [,] ( ( Y + ( R / 2 ) ) + ( R / 2 ) ) ) ( F ` ( ( ( X + (
    R / 2 ) ) + ( R / 2 ) ) + ( _i x. t ) ) ) _d t ) - ( S. ( Y [,] ( Y + ( R
    / 2 ) ) ) ( F ` ( X + ( _i x. t ) ) ) _d t + S. ( ( Y + ( R / 2 ) ) [,] (
    ( Y + ( R / 2 ) ) + ( R / 2 ) ) ) ( F ` ( X + ( _i x. t ) ) ) _d t ) ) ) )
    ) $=
    wph cX cr wcel cY cr wcel cR crp wcel w3a cF cA cc ccncf co wcel vz cv cre
      cfv cX cX cR c2 cdiv co caddc co cicc co wcel vz cv cim cfv cY cY cR c2
      cdiv co caddc co cicc co wcel wa vz cc crab cA wss vz cv cre cfv cX cR
      c2 cdiv co caddc co cX cR c2 cdiv co caddc co cR c2 cdiv co caddc co
      cicc co wcel vz cv cim cfv cY cY cR c2 cdiv co caddc co cicc co wcel wa
      vz cc crab cA wss w3a vz cv cre cfv cX cX cR c2 cdiv co caddc co cicc co
      wcel vz cv cim cfv cY cR c2 cdiv co caddc co cY cR c2 cdiv co caddc co
      cR c2 cdiv co caddc co cicc co wcel wa vz cc crab cA wss vz cv cre cfv
      cX cR c2 cdiv co caddc co cX cR c2 cdiv co caddc co cR c2 cdiv co caddc
      co cicc co wcel vz cv cim cfv cY cR c2 cdiv co caddc co cY cR c2 cdiv co
      caddc co cR c2 cdiv co caddc co cicc co wcel wa vz cc crab cA wss wa w3a
      vt cX cX cR caddc co cicc co vt cv ci cY cmul co caddc co cF cfv citg vt
      cX cX cR caddc co cicc co vt cv ci cY cR caddc co cmul co caddc co cF
      cfv citg cmin co ci vt cY cY cR caddc co cicc co cX cR caddc co ci vt cv
      cmul co caddc co cF cfv citg vt cY cY cR caddc co cicc co cX ci vt cv
      cmul co caddc co cF cfv citg cmin co cmul co caddc co vt cX cX cR c2
      cdiv co caddc co cicc co vt cv ci cY cmul co caddc co cF cfv citg vt cX
      cR c2 cdiv co caddc co cX cR c2 cdiv co caddc co cR c2 cdiv co caddc co
      cicc co vt cv ci cY cmul co caddc co cF cfv citg caddc co vt cX cX cR c2
      cdiv co caddc co cicc co vt cv ci cY cR c2 cdiv co caddc co cR c2 cdiv
      co caddc co cmul co caddc co cF cfv citg vt cX cR c2 cdiv co caddc co cX
      cR c2 cdiv co caddc co cR c2 cdiv co caddc co cicc co vt cv ci cY cR c2
      cdiv co caddc co cR c2 cdiv co caddc co cmul co caddc co cF cfv citg
      caddc co cmin co ci vt cY cY cR c2 cdiv co caddc co cicc co cX cR c2
      cdiv co caddc co cR c2 cdiv co caddc co ci vt cv cmul co caddc co cF cfv
      citg vt cY cR c2 cdiv co caddc co cY cR c2 cdiv co caddc co cR c2 cdiv
      co caddc co cicc co cX cR c2 cdiv co caddc co cR c2 cdiv co caddc co ci
      vt cv cmul co caddc co cF cfv citg caddc co vt cY cY cR c2 cdiv co caddc
      co cicc co cX ci vt cv cmul co caddc co cF cfv citg vt cY cR c2 cdiv co
      caddc co cY cR c2 cdiv co caddc co cR c2 cdiv co caddc co cicc co cX ci
      vt cv cmul co caddc co cF cfv citg caddc co cmin co cmul co caddc co
      wceq wph cX cr wcel cY cr wcel cR crp wcel w3a cF cA cc ccncf co wcel vz
      cv cre cfv cX cX cR c2 cdiv co caddc co cicc co wcel vz cv cim cfv cY cY
      cR c2 cdiv co caddc co cicc co wcel wa vz cc crab cA wss vz cv cre cfv
      cX cR c2 cdiv co caddc co cX cR c2 cdiv co caddc co cR c2 cdiv co caddc
      co cicc co wcel vz cv cim cfv cY cY cR c2 cdiv co caddc co cicc co wcel
      wa vz cc crab cA wss w3a vz cv cre cfv cX cX cR c2 cdiv co caddc co cicc
      co wcel vz cv cim cfv cY cR c2 cdiv co caddc co cY cR c2 cdiv co caddc
      co cR c2 cdiv co caddc co cicc co wcel wa vz cc crab cA wss vz cv cre
      cfv cX cR c2 cdiv co caddc co cX cR c2 cdiv co caddc co cR c2 cdiv co
      caddc co cicc co wcel vz cv cim cfv cY cR c2 cdiv co caddc co cY cR c2
      cdiv co caddc co cR c2 cdiv co caddc co cicc co wcel wa vz cc crab cA
      wss wa wph cX cr wcel cY cr wcel cR crp wcel rmblouterd.1 rmblouterd.2
      rmblouterd.3 3jca wph cF cA cc ccncf co wcel vz cv cre cfv cX cX cR c2
      cdiv co caddc co cicc co wcel vz cv cim cfv cY cY cR c2 cdiv co caddc co
      cicc co wcel wa vz cc crab cA wss vz cv cre cfv cX cR c2 cdiv co caddc
      co cX cR c2 cdiv co caddc co cR c2 cdiv co caddc co cicc co wcel vz cv
      cim cfv cY cY cR c2 cdiv co caddc co cicc co wcel wa vz cc crab cA wss
      rmblouterd.4 rmblouterd.5 rmblouterd.6 3jca wph vz cv cre cfv cX cX cR
      c2 cdiv co caddc co cicc co wcel vz cv cim cfv cY cR c2 cdiv co caddc co
      cY cR c2 cdiv co caddc co cR c2 cdiv co caddc co cicc co wcel wa vz cc
      crab cA wss vz cv cre cfv cX cR c2 cdiv co caddc co cX cR c2 cdiv co
      caddc co cR c2 cdiv co caddc co cicc co wcel vz cv cim cfv cY cR c2 cdiv
      co caddc co cY cR c2 cdiv co caddc co cR c2 cdiv co caddc co cicc co
      wcel wa vz cc crab cA wss rmblouterd.7 rmblouterd.8 jca 3jca cX cr wcel
      cY cr wcel cR crp wcel w3a cF cA cc ccncf co wcel vz cv cre cfv cX cX cR
      c2 cdiv co caddc co cicc co wcel vz cv cim cfv cY cY cR c2 cdiv co caddc
      co cicc co wcel wa vz cc crab cA wss vz cv cre cfv cX cR c2 cdiv co
      caddc co cX cR c2 cdiv co caddc co cR c2 cdiv co caddc co cicc co wcel
      vz cv cim cfv cY cY cR c2 cdiv co caddc co cicc co wcel wa vz cc crab cA
      wss w3a vz cv cre cfv cX cX cR c2 cdiv co caddc co cicc co wcel vz cv
      cim cfv cY cR c2 cdiv co caddc co cY cR c2 cdiv co caddc co cR c2 cdiv
      co caddc co cicc co wcel wa vz cc crab cA wss vz cv cre cfv cX cR c2
      cdiv co caddc co cX cR c2 cdiv co caddc co cR c2 cdiv co caddc co cicc
      co wcel vz cv cim cfv cY cR c2 cdiv co caddc co cY cR c2 cdiv co caddc
      co cR c2 cdiv co caddc co cicc co wcel wa vz cc crab cA wss wa w3a vz vt
      cA cR cF cX cY cX cr wcel cY cr wcel cR crp wcel cF cA cc ccncf co wcel
      vz cv cre cfv cX cX cR c2 cdiv co caddc co cicc co wcel vz cv cim cfv cY
      cY cR c2 cdiv co caddc co cicc co wcel wa vz cc crab cA wss vz cv cre
      cfv cX cR c2 cdiv co caddc co cX cR c2 cdiv co caddc co cR c2 cdiv co
      caddc co cicc co wcel vz cv cim cfv cY cY cR c2 cdiv co caddc co cicc co
      wcel wa vz cc crab cA wss w3a vz cv cre cfv cX cX cR c2 cdiv co caddc co
      cicc co wcel vz cv cim cfv cY cR c2 cdiv co caddc co cY cR c2 cdiv co
      caddc co cR c2 cdiv co caddc co cicc co wcel wa vz cc crab cA wss vz cv
      cre cfv cX cR c2 cdiv co caddc co cX cR c2 cdiv co caddc co cR c2 cdiv
      co caddc co cicc co wcel vz cv cim cfv cY cR c2 cdiv co caddc co cY cR
      c2 cdiv co caddc co cR c2 cdiv co caddc co cicc co wcel wa vz cc crab cA
      wss wa simp11 cX cr wcel cY cr wcel cR crp wcel cF cA cc ccncf co wcel
      vz cv cre cfv cX cX cR c2 cdiv co caddc co cicc co wcel vz cv cim cfv cY
      cY cR c2 cdiv co caddc co cicc co wcel wa vz cc crab cA wss vz cv cre
      cfv cX cR c2 cdiv co caddc co cX cR c2 cdiv co caddc co cR c2 cdiv co
      caddc co cicc co wcel vz cv cim cfv cY cY cR c2 cdiv co caddc co cicc co
      wcel wa vz cc crab cA wss w3a vz cv cre cfv cX cX cR c2 cdiv co caddc co
      cicc co wcel vz cv cim cfv cY cR c2 cdiv co caddc co cY cR c2 cdiv co
      caddc co cR c2 cdiv co caddc co cicc co wcel wa vz cc crab cA wss vz cv
      cre cfv cX cR c2 cdiv co caddc co cX cR c2 cdiv co caddc co cR c2 cdiv
      co caddc co cicc co wcel vz cv cim cfv cY cR c2 cdiv co caddc co cY cR
      c2 cdiv co caddc co cR c2 cdiv co caddc co cicc co wcel wa vz cc crab cA
      wss wa simp12 cX cr wcel cY cr wcel cR crp wcel cF cA cc ccncf co wcel
      vz cv cre cfv cX cX cR c2 cdiv co caddc co cicc co wcel vz cv cim cfv cY
      cY cR c2 cdiv co caddc co cicc co wcel wa vz cc crab cA wss vz cv cre
      cfv cX cR c2 cdiv co caddc co cX cR c2 cdiv co caddc co cR c2 cdiv co
      caddc co cicc co wcel vz cv cim cfv cY cY cR c2 cdiv co caddc co cicc co
      wcel wa vz cc crab cA wss w3a vz cv cre cfv cX cX cR c2 cdiv co caddc co
      cicc co wcel vz cv cim cfv cY cR c2 cdiv co caddc co cY cR c2 cdiv co
      caddc co cR c2 cdiv co caddc co cicc co wcel wa vz cc crab cA wss vz cv
      cre cfv cX cR c2 cdiv co caddc co cX cR c2 cdiv co caddc co cR c2 cdiv
      co caddc co cicc co wcel vz cv cim cfv cY cR c2 cdiv co caddc co cY cR
      c2 cdiv co caddc co cR c2 cdiv co caddc co cicc co wcel wa vz cc crab cA
      wss wa simp13 cX cr wcel cY cr wcel cR crp wcel w3a cF cA cc ccncf co
      wcel vz cv cre cfv cX cX cR c2 cdiv co caddc co cicc co wcel vz cv cim
      cfv cY cY cR c2 cdiv co caddc co cicc co wcel wa vz cc crab cA wss vz cv
      cre cfv cX cR c2 cdiv co caddc co cX cR c2 cdiv co caddc co cR c2 cdiv
      co caddc co cicc co wcel vz cv cim cfv cY cY cR c2 cdiv co caddc co cicc
      co wcel wa vz cc crab cA wss vz cv cre cfv cX cX cR c2 cdiv co caddc co
      cicc co wcel vz cv cim cfv cY cR c2 cdiv co caddc co cY cR c2 cdiv co
      caddc co cR c2 cdiv co caddc co cicc co wcel wa vz cc crab cA wss vz cv
      cre cfv cX cR c2 cdiv co caddc co cX cR c2 cdiv co caddc co cR c2 cdiv
      co caddc co cicc co wcel vz cv cim cfv cY cR c2 cdiv co caddc co cY cR
      c2 cdiv co caddc co cR c2 cdiv co caddc co cicc co wcel wa vz cc crab cA
      wss wa simp21 cX cr wcel cY cr wcel cR crp wcel w3a cF cA cc ccncf co
      wcel vz cv cre cfv cX cX cR c2 cdiv co caddc co cicc co wcel vz cv cim
      cfv cY cY cR c2 cdiv co caddc co cicc co wcel wa vz cc crab cA wss vz cv
      cre cfv cX cR c2 cdiv co caddc co cX cR c2 cdiv co caddc co cR c2 cdiv
      co caddc co cicc co wcel vz cv cim cfv cY cY cR c2 cdiv co caddc co cicc
      co wcel wa vz cc crab cA wss vz cv cre cfv cX cX cR c2 cdiv co caddc co
      cicc co wcel vz cv cim cfv cY cR c2 cdiv co caddc co cY cR c2 cdiv co
      caddc co cR c2 cdiv co caddc co cicc co wcel wa vz cc crab cA wss vz cv
      cre cfv cX cR c2 cdiv co caddc co cX cR c2 cdiv co caddc co cR c2 cdiv
      co caddc co cicc co wcel vz cv cim cfv cY cR c2 cdiv co caddc co cY cR
      c2 cdiv co caddc co cR c2 cdiv co caddc co cicc co wcel wa vz cc crab cA
      wss wa simp22 cX cr wcel cY cr wcel cR crp wcel w3a cF cA cc ccncf co
      wcel vz cv cre cfv cX cX cR c2 cdiv co caddc co cicc co wcel vz cv cim
      cfv cY cY cR c2 cdiv co caddc co cicc co wcel wa vz cc crab cA wss vz cv
      cre cfv cX cR c2 cdiv co caddc co cX cR c2 cdiv co caddc co cR c2 cdiv
      co caddc co cicc co wcel vz cv cim cfv cY cY cR c2 cdiv co caddc co cicc
      co wcel wa vz cc crab cA wss vz cv cre cfv cX cX cR c2 cdiv co caddc co
      cicc co wcel vz cv cim cfv cY cR c2 cdiv co caddc co cY cR c2 cdiv co
      caddc co cR c2 cdiv co caddc co cicc co wcel wa vz cc crab cA wss vz cv
      cre cfv cX cR c2 cdiv co caddc co cX cR c2 cdiv co caddc co cR c2 cdiv
      co caddc co cicc co wcel vz cv cim cfv cY cR c2 cdiv co caddc co cY cR
      c2 cdiv co caddc co cR c2 cdiv co caddc co cicc co wcel wa vz cc crab cA
      wss wa simp23 cX cr wcel cY cr wcel cR crp wcel w3a cF cA cc ccncf co
      wcel vz cv cre cfv cX cX cR c2 cdiv co caddc co cicc co wcel vz cv cim
      cfv cY cY cR c2 cdiv co caddc co cicc co wcel wa vz cc crab cA wss vz cv
      cre cfv cX cR c2 cdiv co caddc co cX cR c2 cdiv co caddc co cR c2 cdiv
      co caddc co cicc co wcel vz cv cim cfv cY cY cR c2 cdiv co caddc co cicc
      co wcel wa vz cc crab cA wss w3a vz cv cre cfv cX cX cR c2 cdiv co caddc
      co cicc co wcel vz cv cim cfv cY cR c2 cdiv co caddc co cY cR c2 cdiv co
      caddc co cR c2 cdiv co caddc co cicc co wcel wa vz cc crab cA wss vz cv
      cre cfv cX cR c2 cdiv co caddc co cX cR c2 cdiv co caddc co cR c2 cdiv
      co caddc co cicc co wcel vz cv cim cfv cY cR c2 cdiv co caddc co cY cR
      c2 cdiv co caddc co cR c2 cdiv co caddc co cicc co wcel wa vz cc crab cA
      wss simp3l cX cr wcel cY cr wcel cR crp wcel w3a cF cA cc ccncf co wcel
      vz cv cre cfv cX cX cR c2 cdiv co caddc co cicc co wcel vz cv cim cfv cY
      cY cR c2 cdiv co caddc co cicc co wcel wa vz cc crab cA wss vz cv cre
      cfv cX cR c2 cdiv co caddc co cX cR c2 cdiv co caddc co cR c2 cdiv co
      caddc co cicc co wcel vz cv cim cfv cY cY cR c2 cdiv co caddc co cicc co
      wcel wa vz cc crab cA wss w3a vz cv cre cfv cX cX cR c2 cdiv co caddc co
      cicc co wcel vz cv cim cfv cY cR c2 cdiv co caddc co cY cR c2 cdiv co
      caddc co cR c2 cdiv co caddc co cicc co wcel wa vz cc crab cA wss vz cv
      cre cfv cX cR c2 cdiv co caddc co cX cR c2 cdiv co caddc co cR c2 cdiv
      co caddc co cicc co wcel vz cv cim cfv cY cR c2 cdiv co caddc co cY cR
      c2 cdiv co caddc co cR c2 cdiv co caddc co cicc co wcel wa vz cc crab cA
      wss simp3r rmblouter syl $.
$}

${
  $d t z $.
  $d t F $.
  $d t A $.
  $d t R $.
  $d t X $.
  $d t Y $.
  $d z X $.
  $d z Y $.
  $d z R $.
  rmblsplit4.1 $e |- ( ph -> X e. RR ) $.
  rmblsplit4.2 $e |- ( ph -> Y e. RR ) $.
  rmblsplit4.3 $e |- ( ph -> R e. RR+ ) $.
  rmblsplit4.4 $e |- ( ph -> F e. ( A -cn-> CC ) ) $.
  rmblsplit4.5 $e |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( X [,] ( X + ( R / 2
    ) ) ) /\ ( Im ` z ) e. ( Y [,] ( Y + ( R / 2 ) ) ) ) } C_ A ) $.
  rmblsplit4.6 $e |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( ( X + ( R / 2 ) )
    [,] ( ( X + ( R / 2 ) ) + ( R / 2 ) ) ) /\ ( Im ` z ) e. ( Y [,] ( Y + ( R
    / 2 ) ) ) ) } C_ A ) $.
  rmblsplit4.7 $e |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( X [,] ( X + ( R / 2
    ) ) ) /\ ( Im ` z ) e. ( ( Y + ( R / 2 ) ) [,] ( ( Y + ( R / 2 ) ) + ( R /
    2 ) ) ) ) } C_ A ) $.
  rmblsplit4.8 $e |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( ( X + ( R / 2 ) )
    [,] ( ( X + ( R / 2 ) ) + ( R / 2 ) ) ) /\ ( Im ` z ) e. ( ( Y + ( R / 2 )
    ) [,] ( ( Y + ( R / 2 ) ) + ( R / 2 ) ) ) ) } C_ A ) $.
  $( The boundary integral splits into four child integrals whenever each
    child lies in the domain of continuity. $)
  rmblsplit4 $p |- ( ph -> ( ( S. ( X [,] ( X + R ) ) ( F ` ( t + ( _i x. Y )
    ) ) _d t - S. ( X [,] ( X + R ) ) ( F ` ( t + ( _i x. ( Y + R ) ) ) ) _d t
    ) + ( _i x. ( S. ( Y [,] ( Y + R ) ) ( F ` ( ( X + R ) + ( _i x. t ) ) )
    _d t - S. ( Y [,] ( Y + R ) ) ( F ` ( X + ( _i x. t ) ) ) _d t ) ) ) = ( (
    ( ( S. ( X [,] ( X + ( R / 2 ) ) ) ( F ` ( t + ( _i x. Y ) ) ) _d t - S. (
    X [,] ( X + ( R / 2 ) ) ) ( F ` ( t + ( _i x. ( Y + ( R / 2 ) ) ) ) ) _d t
    ) + ( _i x. ( S. ( Y [,] ( Y + ( R / 2 ) ) ) ( F ` ( ( X + ( R / 2 ) ) + (
    _i x. t ) ) ) _d t - S. ( Y [,] ( Y + ( R / 2 ) ) ) ( F ` ( X + ( _i x. t
    ) ) ) _d t ) ) ) + ( ( S. ( ( X + ( R / 2 ) ) [,] ( ( X + ( R / 2 ) ) + (
    R / 2 ) ) ) ( F ` ( t + ( _i x. Y ) ) ) _d t - S. ( ( X + ( R / 2 ) ) [,]
    ( ( X + ( R / 2 ) ) + ( R / 2 ) ) ) ( F ` ( t + ( _i x. ( Y + ( R / 2 ) )
    ) ) ) _d t ) + ( _i x. ( S. ( Y [,] ( Y + ( R / 2 ) ) ) ( F ` ( ( ( X + (
    R / 2 ) ) + ( R / 2 ) ) + ( _i x. t ) ) ) _d t - S. ( Y [,] ( Y + ( R / 2
    ) ) ) ( F ` ( ( X + ( R / 2 ) ) + ( _i x. t ) ) ) _d t ) ) ) ) + ( ( ( S.
    ( X [,] ( X + ( R / 2 ) ) ) ( F ` ( t + ( _i x. ( Y + ( R / 2 ) ) ) ) ) _d
    t - S. ( X [,] ( X + ( R / 2 ) ) ) ( F ` ( t + ( _i x. ( ( Y + ( R / 2 ) )
    + ( R / 2 ) ) ) ) ) _d t ) + ( _i x. ( S. ( ( Y + ( R / 2 ) ) [,] ( ( Y +
    ( R / 2 ) ) + ( R / 2 ) ) ) ( F ` ( ( X + ( R / 2 ) ) + ( _i x. t ) ) ) _d
    t - S. ( ( Y + ( R / 2 ) ) [,] ( ( Y + ( R / 2 ) ) + ( R / 2 ) ) ) ( F ` (
    X + ( _i x. t ) ) ) _d t ) ) ) + ( ( S. ( ( X + ( R / 2 ) ) [,] ( ( X + (
    R / 2 ) ) + ( R / 2 ) ) ) ( F ` ( t + ( _i x. ( Y + ( R / 2 ) ) ) ) ) _d t
    - S. ( ( X + ( R / 2 ) ) [,] ( ( X + ( R / 2 ) ) + ( R / 2 ) ) ) ( F ` ( t
    + ( _i x. ( ( Y + ( R / 2 ) ) + ( R / 2 ) ) ) ) ) _d t ) + ( _i x. ( S. (
    ( Y + ( R / 2 ) ) [,] ( ( Y + ( R / 2 ) ) + ( R / 2 ) ) ) ( F ` ( ( ( X +
    ( R / 2 ) ) + ( R / 2 ) ) + ( _i x. t ) ) ) _d t - S. ( ( Y + ( R / 2 ) )
    [,] ( ( Y + ( R / 2 ) ) + ( R / 2 ) ) ) ( F ` ( ( X + ( R / 2 ) ) + ( _i
    x. t ) ) ) _d t ) ) ) ) ) ) $=
    wph vt cX cX cR caddc co cicc co vt cv ci cY cmul co caddc co cF cfv citg
      vt cX cX cR caddc co cicc co vt cv ci cY cR caddc co cmul co caddc co cF
      cfv citg cmin co ci vt cY cY cR caddc co cicc co cX cR caddc co ci vt cv
      cmul co caddc co cF cfv citg vt cY cY cR caddc co cicc co cX ci vt cv
      cmul co caddc co cF cfv citg cmin co cmul co caddc co vt cX cX cR c2
      cdiv co caddc co cicc co vt cv ci cY cmul co caddc co cF cfv citg vt cX
      cR c2 cdiv co caddc co cX cR c2 cdiv co caddc co cR c2 cdiv co caddc co
      cicc co vt cv ci cY cmul co caddc co cF cfv citg caddc co vt cX cX cR c2
      cdiv co caddc co cicc co vt cv ci cY cR c2 cdiv co caddc co cR c2 cdiv
      co caddc co cmul co caddc co cF cfv citg vt cX cR c2 cdiv co caddc co cX
      cR c2 cdiv co caddc co cR c2 cdiv co caddc co cicc co vt cv ci cY cR c2
      cdiv co caddc co cR c2 cdiv co caddc co cmul co caddc co cF cfv citg
      caddc co cmin co ci vt cY cY cR c2 cdiv co caddc co cicc co cX cR c2
      cdiv co caddc co cR c2 cdiv co caddc co ci vt cv cmul co caddc co cF cfv
      citg vt cY cR c2 cdiv co caddc co cY cR c2 cdiv co caddc co cR c2 cdiv
      co caddc co cicc co cX cR c2 cdiv co caddc co cR c2 cdiv co caddc co ci
      vt cv cmul co caddc co cF cfv citg caddc co vt cY cY cR c2 cdiv co caddc
      co cicc co cX ci vt cv cmul co caddc co cF cfv citg vt cY cR c2 cdiv co
      caddc co cY cR c2 cdiv co caddc co cR c2 cdiv co caddc co cicc co cX ci
      vt cv cmul co caddc co cF cfv citg caddc co cmin co cmul co caddc co vt
      cX cX cR c2 cdiv co caddc co cicc co vt cv ci cY cmul co caddc co cF cfv
      citg vt cX cX cR c2 cdiv co caddc co cicc co vt cv ci cY cR c2 cdiv co
      caddc co cmul co caddc co cF cfv citg cmin co ci vt cY cY cR c2 cdiv co
      caddc co cicc co cX cR c2 cdiv co caddc co ci vt cv cmul co caddc co cF
      cfv citg vt cY cY cR c2 cdiv co caddc co cicc co cX ci vt cv cmul co
      caddc co cF cfv citg cmin co cmul co caddc co vt cX cR c2 cdiv co caddc
      co cX cR c2 cdiv co caddc co cR c2 cdiv co caddc co cicc co vt cv ci cY
      cmul co caddc co cF cfv citg vt cX cR c2 cdiv co caddc co cX cR c2 cdiv
      co caddc co cR c2 cdiv co caddc co cicc co vt cv ci cY cR c2 cdiv co
      caddc co cmul co caddc co cF cfv citg cmin co ci vt cY cY cR c2 cdiv co
      caddc co cicc co cX cR c2 cdiv co caddc co cR c2 cdiv co caddc co ci vt
      cv cmul co caddc co cF cfv citg vt cY cY cR c2 cdiv co caddc co cicc co
      cX cR c2 cdiv co caddc co ci vt cv cmul co caddc co cF cfv citg cmin co
      cmul co caddc co caddc co vt cX cX cR c2 cdiv co caddc co cicc co vt cv
      ci cY cR c2 cdiv co caddc co cmul co caddc co cF cfv citg vt cX cX cR c2
      cdiv co caddc co cicc co vt cv ci cY cR c2 cdiv co caddc co cR c2 cdiv
      co caddc co cmul co caddc co cF cfv citg cmin co ci vt cY cR c2 cdiv co
      caddc co cY cR c2 cdiv co caddc co cR c2 cdiv co caddc co cicc co cX cR
      c2 cdiv co caddc co ci vt cv cmul co caddc co cF cfv citg vt cY cR c2
      cdiv co caddc co cY cR c2 cdiv co caddc co cR c2 cdiv co caddc co cicc
      co cX ci vt cv cmul co caddc co cF cfv citg cmin co cmul co caddc co vt
      cX cR c2 cdiv co caddc co cX cR c2 cdiv co caddc co cR c2 cdiv co caddc
      co cicc co vt cv ci cY cR c2 cdiv co caddc co cmul co caddc co cF cfv
      citg vt cX cR c2 cdiv co caddc co cX cR c2 cdiv co caddc co cR c2 cdiv
      co caddc co cicc co vt cv ci cY cR c2 cdiv co caddc co cR c2 cdiv co
      caddc co cmul co caddc co cF cfv citg cmin co ci vt cY cR c2 cdiv co
      caddc co cY cR c2 cdiv co caddc co cR c2 cdiv co caddc co cicc co cX cR
      c2 cdiv co caddc co cR c2 cdiv co caddc co ci vt cv cmul co caddc co cF
      cfv citg vt cY cR c2 cdiv co caddc co cY cR c2 cdiv co caddc co cR c2
      cdiv co caddc co cicc co cX cR c2 cdiv co caddc co ci vt cv cmul co
      caddc co cF cfv citg cmin co cmul co caddc co caddc co caddc co wph vz
      vt cA cR cF cX cY rmblsplit4.1 rmblsplit4.2 rmblsplit4.3 rmblsplit4.4
      rmblsplit4.5 rmblsplit4.6 rmblsplit4.7 rmblsplit4.8 rmblouterd wph vz vt
      cA cR cF cX cY rmblsplit4.1 rmblsplit4.2 rmblsplit4.3 rmblsplit4.4
      rmblsplit4.5 rmblsplit4.6 rmblsplit4.7 rmblsplit4.8 rmblinner eqtr4d $.
$}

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
  rmblsplit.1 $e |- ( ph -> X e. RR ) $.
  rmblsplit.2 $e |- ( ph -> Y e. RR ) $.
  rmblsplit.3 $e |- ( ph -> R e. RR+ ) $.
  rmblsplit.4 $e |- ( ph -> F e. ( A -cn-> CC ) ) $.
  rmblsplit.5 $e |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( X [,] ( X + R ) ) /\
    ( Im ` z ) e. ( Y [,] ( Y + R ) ) ) } C_ A ) $.
  $( Subdivision of a positively oriented square. The four child squares are
    ordered lower left, lower right, upper left, upper right. $)
  rmblsplit $p |- ( ph -> ( ( S. ( X [,] ( X + R ) ) ( F ` ( t + ( _i x. Y ) )
    ) _d t - S. ( X [,] ( X + R ) ) ( F ` ( t + ( _i x. ( Y + R ) ) ) ) _d t )
    + ( _i x. ( S. ( Y [,] ( Y + R ) ) ( F ` ( ( X + R ) + ( _i x. t ) ) ) _d
    t - S. ( Y [,] ( Y + R ) ) ( F ` ( X + ( _i x. t ) ) ) _d t ) ) ) = ( ( (
    ( S. ( X [,] ( X + ( R / 2 ) ) ) ( F ` ( t + ( _i x. Y ) ) ) _d t - S. ( X
    [,] ( X + ( R / 2 ) ) ) ( F ` ( t + ( _i x. ( Y + ( R / 2 ) ) ) ) ) _d t )
    + ( _i x. ( S. ( Y [,] ( Y + ( R / 2 ) ) ) ( F ` ( ( X + ( R / 2 ) ) + (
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
    wph vz vt cA cR cF cX cY rmblsplit.1 rmblsplit.2 rmblsplit.3 rmblsplit.4
      wph vz cv cre cfv cX cX cR c2 cdiv co caddc co cicc co wcel vz cv cim
      cfv cY cY cR c2 cdiv co caddc co cicc co wcel wa vz cc crab vz cv cre
      cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc
      co wcel wa vz cc crab cA wph vz cR cX cY rmblsplit.1 rmblsplit.2
      rmblsplit.3 rmrtsqchild1 rmblsplit.5 sstrd wph vz cv cre cfv cX cR c2
      cdiv co caddc co cX cR c2 cdiv co caddc co cR c2 cdiv co caddc co cicc
      co wcel vz cv cim cfv cY cY cR c2 cdiv co caddc co cicc co wcel wa vz cc
      crab vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR
      caddc co cicc co wcel wa vz cc crab cA wph vz cR cX cY rmblsplit.1
      rmblsplit.2 rmblsplit.3 rmrtsqchild2 rmblsplit.5 sstrd wph vz cv cre cfv
      cX cX cR c2 cdiv co caddc co cicc co wcel vz cv cim cfv cY cR c2 cdiv co
      caddc co cY cR c2 cdiv co caddc co cR c2 cdiv co caddc co cicc co wcel
      wa vz cc crab vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv
      cY cY cR caddc co cicc co wcel wa vz cc crab cA wph vz cR cX cY
      rmblsplit.1 rmblsplit.2 rmblsplit.3 rmrtsqchild3 rmblsplit.5 sstrd wph
      vz cv cre cfv cX cR c2 cdiv co caddc co cX cR c2 cdiv co caddc co cR c2
      cdiv co caddc co cicc co wcel vz cv cim cfv cY cR c2 cdiv co caddc co cY
      cR c2 cdiv co caddc co cR c2 cdiv co caddc co cicc co wcel wa vz cc crab
      vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR
      caddc co cicc co wcel wa vz cc crab cA wph vz cR cX cY rmblsplit.1
      rmblsplit.2 rmblsplit.3 rmrtsqchild4 rmblsplit.5 sstrd rmblsplit4 $.
  rmblbnd.1 $e |- ( ph -> T e. RR+ ) $.
  rmblbnd.2 $e |- ( ph -> ( abs ` ( ( S. ( X [,] ( X + ( R / 2 ) ) ) ( F ` ( t
    + ( _i x. Y ) ) ) _d t - S. ( X [,] ( X + ( R / 2 ) ) ) ( F ` ( t + ( _i
    x. ( Y + ( R / 2 ) ) ) ) ) _d t ) + ( _i x. ( S. ( Y [,] ( Y + ( R / 2 ) )
    ) ( F ` ( ( X + ( R / 2 ) ) + ( _i x. t ) ) ) _d t - S. ( Y [,] ( Y + ( R
    / 2 ) ) ) ( F ` ( X + ( _i x. t ) ) ) _d t ) ) ) ) <_ ( T x. ( ( R / 2 ) ^
    2 ) ) ) $.
  rmblbnd.3 $e |- ( ph -> ( abs ` ( ( S. ( ( X + ( R / 2 ) ) [,] ( ( X + ( R /
    2 ) ) + ( R / 2 ) ) ) ( F ` ( t + ( _i x. Y ) ) ) _d t - S. ( ( X + ( R /
    2 ) ) [,] ( ( X + ( R / 2 ) ) + ( R / 2 ) ) ) ( F ` ( t + ( _i x. ( Y + (
    R / 2 ) ) ) ) ) _d t ) + ( _i x. ( S. ( Y [,] ( Y + ( R / 2 ) ) ) ( F ` (
    ( ( X + ( R / 2 ) ) + ( R / 2 ) ) + ( _i x. t ) ) ) _d t - S. ( Y [,] ( Y
    + ( R / 2 ) ) ) ( F ` ( ( X + ( R / 2 ) ) + ( _i x. t ) ) ) _d t ) ) ) )
    <_ ( T x. ( ( R / 2 ) ^ 2 ) ) ) $.
  rmblbnd.4 $e |- ( ph -> ( abs ` ( ( S. ( X [,] ( X + ( R / 2 ) ) ) ( F ` ( t
    + ( _i x. ( Y + ( R / 2 ) ) ) ) ) _d t - S. ( X [,] ( X + ( R / 2 ) ) ) (
    F ` ( t + ( _i x. ( ( Y + ( R / 2 ) ) + ( R / 2 ) ) ) ) ) _d t ) + ( _i x.
    ( S. ( ( Y + ( R / 2 ) ) [,] ( ( Y + ( R / 2 ) ) + ( R / 2 ) ) ) ( F ` ( (
    X + ( R / 2 ) ) + ( _i x. t ) ) ) _d t - S. ( ( Y + ( R / 2 ) ) [,] ( ( Y
    + ( R / 2 ) ) + ( R / 2 ) ) ) ( F ` ( X + ( _i x. t ) ) ) _d t ) ) ) ) <_
    ( T x. ( ( R / 2 ) ^ 2 ) ) ) $.
  rmblbnd.5 $e |- ( ph -> ( abs ` ( ( S. ( ( X + ( R / 2 ) ) [,] ( ( X + ( R /
    2 ) ) + ( R / 2 ) ) ) ( F ` ( t + ( _i x. ( Y + ( R / 2 ) ) ) ) ) _d t -
    S. ( ( X + ( R / 2 ) ) [,] ( ( X + ( R / 2 ) ) + ( R / 2 ) ) ) ( F ` ( t +
    ( _i x. ( ( Y + ( R / 2 ) ) + ( R / 2 ) ) ) ) ) _d t ) + ( _i x. ( S. ( (
    Y + ( R / 2 ) ) [,] ( ( Y + ( R / 2 ) ) + ( R / 2 ) ) ) ( F ` ( ( ( X + (
    R / 2 ) ) + ( R / 2 ) ) + ( _i x. t ) ) ) _d t - S. ( ( Y + ( R / 2 ) )
    [,] ( ( Y + ( R / 2 ) ) + ( R / 2 ) ) ) ( F ` ( ( X + ( R / 2 ) ) + ( _i
    x. t ) ) ) _d t ) ) ) ) <_ ( T x. ( ( R / 2 ) ^ 2 ) ) ) $.
  $( An area estimate holding for all four equal child squares holds for their
    parent with the same coefficient. $)
  rmblbnd $p |- ( ph -> ( abs ` ( ( S. ( X [,] ( X + R ) ) ( F ` ( t + ( _i x.
    Y ) ) ) _d t - S. ( X [,] ( X + R ) ) ( F ` ( t + ( _i x. ( Y + R ) ) ) )
    _d t ) + ( _i x. ( S. ( Y [,] ( Y + R ) ) ( F ` ( ( X + R ) + ( _i x. t )
    ) ) _d t - S. ( Y [,] ( Y + R ) ) ( F ` ( X + ( _i x. t ) ) ) _d t ) ) ) )
    <_ ( T x. ( R ^ 2 ) ) ) $=
    wph vt cX cX cR caddc co cicc co vt cv ci cY cmul co caddc co cF cfv citg
      vt cX cX cR caddc co cicc co vt cv ci cY cR caddc co cmul co caddc co cF
      cfv citg cmin co ci vt cY cY cR caddc co cicc co cX cR caddc co ci vt cv
      cmul co caddc co cF cfv citg vt cY cY cR caddc co cicc co cX ci vt cv
      cmul co caddc co cF cfv citg cmin co cmul co caddc co cabs cfv vt cX cX
      cR c2 cdiv co caddc co cicc co vt cv ci cY cmul co caddc co cF cfv citg
      vt cX cX cR c2 cdiv co caddc co cicc co vt cv ci cY cR c2 cdiv co caddc
      co cmul co caddc co cF cfv citg cmin co ci vt cY cY cR c2 cdiv co caddc
      co cicc co cX cR c2 cdiv co caddc co ci vt cv cmul co caddc co cF cfv
      citg vt cY cY cR c2 cdiv co caddc co cicc co cX ci vt cv cmul co caddc
      co cF cfv citg cmin co cmul co caddc co vt cX cR c2 cdiv co caddc co cX
      cR c2 cdiv co caddc co cR c2 cdiv co caddc co cicc co vt cv ci cY cmul
      co caddc co cF cfv citg vt cX cR c2 cdiv co caddc co cX cR c2 cdiv co
      caddc co cR c2 cdiv co caddc co cicc co vt cv ci cY cR c2 cdiv co caddc
      co cmul co caddc co cF cfv citg cmin co ci vt cY cY cR c2 cdiv co caddc
      co cicc co cX cR c2 cdiv co caddc co cR c2 cdiv co caddc co ci vt cv
      cmul co caddc co cF cfv citg vt cY cY cR c2 cdiv co caddc co cicc co cX
      cR c2 cdiv co caddc co ci vt cv cmul co caddc co cF cfv citg cmin co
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
      caddc co cF cfv citg cmin co cmul co caddc co caddc co caddc co cabs cfv
      cT cR c2 cexp co cmul co cle wph vt cX cX cR caddc co cicc co vt cv ci
      cY cmul co caddc co cF cfv citg vt cX cX cR caddc co cicc co vt cv ci cY
      cR caddc co cmul co caddc co cF cfv citg cmin co ci vt cY cY cR caddc co
      cicc co cX cR caddc co ci vt cv cmul co caddc co cF cfv citg vt cY cY cR
      caddc co cicc co cX ci vt cv cmul co caddc co cF cfv citg cmin co cmul
      co caddc co vt cX cX cR c2 cdiv co caddc co cicc co vt cv ci cY cmul co
      caddc co cF cfv citg vt cX cX cR c2 cdiv co caddc co cicc co vt cv ci cY
      cR c2 cdiv co caddc co cmul co caddc co cF cfv citg cmin co ci vt cY cY
      cR c2 cdiv co caddc co cicc co cX cR c2 cdiv co caddc co ci vt cv cmul
      co caddc co cF cfv citg vt cY cY cR c2 cdiv co caddc co cicc co cX ci vt
      cv cmul co caddc co cF cfv citg cmin co cmul co caddc co vt cX cR c2
      cdiv co caddc co cX cR c2 cdiv co caddc co cR c2 cdiv co caddc co cicc
      co vt cv ci cY cmul co caddc co cF cfv citg vt cX cR c2 cdiv co caddc co
      cX cR c2 cdiv co caddc co cR c2 cdiv co caddc co cicc co vt cv ci cY cR
      c2 cdiv co caddc co cmul co caddc co cF cfv citg cmin co ci vt cY cY cR
      c2 cdiv co caddc co cicc co cX cR c2 cdiv co caddc co cR c2 cdiv co
      caddc co ci vt cv cmul co caddc co cF cfv citg vt cY cY cR c2 cdiv co
      caddc co cicc co cX cR c2 cdiv co caddc co ci vt cv cmul co caddc co cF
      cfv citg cmin co cmul co caddc co caddc co vt cX cX cR c2 cdiv co caddc
      co cicc co vt cv ci cY cR c2 cdiv co caddc co cmul co caddc co cF cfv
      citg vt cX cX cR c2 cdiv co caddc co cicc co vt cv ci cY cR c2 cdiv co
      caddc co cR c2 cdiv co caddc co cmul co caddc co cF cfv citg cmin co ci
      vt cY cR c2 cdiv co caddc co cY cR c2 cdiv co caddc co cR c2 cdiv co
      caddc co cicc co cX cR c2 cdiv co caddc co ci vt cv cmul co caddc co cF
      cfv citg vt cY cR c2 cdiv co caddc co cY cR c2 cdiv co caddc co cR c2
      cdiv co caddc co cicc co cX ci vt cv cmul co caddc co cF cfv citg cmin
      co cmul co caddc co vt cX cR c2 cdiv co caddc co cX cR c2 cdiv co caddc
      co cR c2 cdiv co caddc co cicc co vt cv ci cY cR c2 cdiv co caddc co
      cmul co caddc co cF cfv citg vt cX cR c2 cdiv co caddc co cX cR c2 cdiv
      co caddc co cR c2 cdiv co caddc co cicc co vt cv ci cY cR c2 cdiv co
      caddc co cR c2 cdiv co caddc co cmul co caddc co cF cfv citg cmin co ci
      vt cY cR c2 cdiv co caddc co cY cR c2 cdiv co caddc co cR c2 cdiv co
      caddc co cicc co cX cR c2 cdiv co caddc co cR c2 cdiv co caddc co ci vt
      cv cmul co caddc co cF cfv citg vt cY cR c2 cdiv co caddc co cY cR c2
      cdiv co caddc co cR c2 cdiv co caddc co cicc co cX cR c2 cdiv co caddc
      co ci vt cv cmul co caddc co cF cfv citg cmin co cmul co caddc co caddc
      co caddc co cabs wph vz vt cA cR cF cX cY rmblsplit.1 rmblsplit.2
      rmblsplit.3 rmblsplit.4 rmblsplit.5 rmblsplit fveq2d wph vt cX cX cR c2
      cdiv co caddc co cicc co vt cv ci cY cmul co caddc co cF cfv citg vt cX
      cX cR c2 cdiv co caddc co cicc co vt cv ci cY cR c2 cdiv co caddc co
      cmul co caddc co cF cfv citg cmin co ci vt cY cY cR c2 cdiv co caddc co
      cicc co cX cR c2 cdiv co caddc co ci vt cv cmul co caddc co cF cfv citg
      vt cY cY cR c2 cdiv co caddc co cicc co cX ci vt cv cmul co caddc co cF
      cfv citg cmin co cmul co caddc co vt cX cR c2 cdiv co caddc co cX cR c2
      cdiv co caddc co cR c2 cdiv co caddc co cicc co vt cv ci cY cmul co
      caddc co cF cfv citg vt cX cR c2 cdiv co caddc co cX cR c2 cdiv co caddc
      co cR c2 cdiv co caddc co cicc co vt cv ci cY cR c2 cdiv co caddc co
      cmul co caddc co cF cfv citg cmin co ci vt cY cY cR c2 cdiv co caddc co
      cicc co cX cR c2 cdiv co caddc co cR c2 cdiv co caddc co ci vt cv cmul
      co caddc co cF cfv citg vt cY cY cR c2 cdiv co caddc co cicc co cX cR c2
      cdiv co caddc co ci vt cv cmul co caddc co cF cfv citg cmin co cmul co
      caddc co vt cX cX cR c2 cdiv co caddc co cicc co vt cv ci cY cR c2 cdiv
      co caddc co cmul co caddc co cF cfv citg vt cX cX cR c2 cdiv co caddc co
      cicc co vt cv ci cY cR c2 cdiv co caddc co cR c2 cdiv co caddc co cmul
      co caddc co cF cfv citg cmin co ci vt cY cR c2 cdiv co caddc co cY cR c2
      cdiv co caddc co cR c2 cdiv co caddc co cicc co cX cR c2 cdiv co caddc
      co ci vt cv cmul co caddc co cF cfv citg vt cY cR c2 cdiv co caddc co cY
      cR c2 cdiv co caddc co cR c2 cdiv co caddc co cicc co cX ci vt cv cmul
      co caddc co cF cfv citg cmin co cmul co caddc co vt cX cR c2 cdiv co
      caddc co cX cR c2 cdiv co caddc co cR c2 cdiv co caddc co cicc co vt cv
      ci cY cR c2 cdiv co caddc co cmul co caddc co cF cfv citg vt cX cR c2
      cdiv co caddc co cX cR c2 cdiv co caddc co cR c2 cdiv co caddc co cicc
      co vt cv ci cY cR c2 cdiv co caddc co cR c2 cdiv co caddc co cmul co
      caddc co cF cfv citg cmin co ci vt cY cR c2 cdiv co caddc co cY cR c2
      cdiv co caddc co cR c2 cdiv co caddc co cicc co cX cR c2 cdiv co caddc
      co cR c2 cdiv co caddc co ci vt cv cmul co caddc co cF cfv citg vt cY cR
      c2 cdiv co caddc co cY cR c2 cdiv co caddc co cR c2 cdiv co caddc co
      cicc co cX cR c2 cdiv co caddc co ci vt cv cmul co caddc co cF cfv citg
      cmin co cmul co caddc co cR cT wph vz vt cA cR c2 cdiv co cF cX cY
      rmblsplit.1 rmblsplit.2 wph cR c2 rmblsplit.3 c2 crp wcel wph 2rp a1i
      rpdivcld rmblsplit.4 wph vz cv cre cfv cX cX cR c2 cdiv co caddc co cicc
      co wcel vz cv cim cfv cY cY cR c2 cdiv co caddc co cicc co wcel wa vz cc
      crab vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR
      caddc co cicc co wcel wa vz cc crab cA wph vz cR cX cY rmblsplit.1
      rmblsplit.2 rmblsplit.3 rmrtsqchild1 rmblsplit.5 sstrd rmblcc wph vz vt
      cA cR c2 cdiv co cF cX cR c2 cdiv co caddc co cY wph cR cX rmblsplit.1
      rmblsplit.3 rmblmid rmblsplit.2 wph cR c2 rmblsplit.3 c2 crp wcel wph
      2rp a1i rpdivcld rmblsplit.4 wph vz cv cre cfv cX cR c2 cdiv co caddc co
      cX cR c2 cdiv co caddc co cR c2 cdiv co caddc co cicc co wcel vz cv cim
      cfv cY cY cR c2 cdiv co caddc co cicc co wcel wa vz cc crab vz cv cre
      cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc
      co wcel wa vz cc crab cA wph vz cR cX cY rmblsplit.1 rmblsplit.2
      rmblsplit.3 rmrtsqchild2 rmblsplit.5 sstrd rmblcc wph vz vt cA cR c2
      cdiv co cF cX cY cR c2 cdiv co caddc co rmblsplit.1 wph cR cY
      rmblsplit.2 rmblsplit.3 rmblmid wph cR c2 rmblsplit.3 c2 crp wcel wph
      2rp a1i rpdivcld rmblsplit.4 wph vz cv cre cfv cX cX cR c2 cdiv co caddc
      co cicc co wcel vz cv cim cfv cY cR c2 cdiv co caddc co cY cR c2 cdiv co
      caddc co cR c2 cdiv co caddc co cicc co wcel wa vz cc crab vz cv cre cfv
      cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co
      wcel wa vz cc crab cA wph vz cR cX cY rmblsplit.1 rmblsplit.2
      rmblsplit.3 rmrtsqchild3 rmblsplit.5 sstrd rmblcc wph vz vt cA cR c2
      cdiv co cF cX cR c2 cdiv co caddc co cY cR c2 cdiv co caddc co wph cR cX
      rmblsplit.1 rmblsplit.3 rmblmid wph cR cY rmblsplit.2 rmblsplit.3
      rmblmid wph cR c2 rmblsplit.3 c2 crp wcel wph 2rp a1i rpdivcld
      rmblsplit.4 wph vz cv cre cfv cX cR c2 cdiv co caddc co cX cR c2 cdiv co
      caddc co cR c2 cdiv co caddc co cicc co wcel vz cv cim cfv cY cR c2 cdiv
      co caddc co cY cR c2 cdiv co caddc co cR c2 cdiv co caddc co cicc co
      wcel wa vz cc crab vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv
      cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab cA wph vz cR cX cY
      rmblsplit.1 rmblsplit.2 rmblsplit.3 rmrtsqchild4 rmblsplit.5 sstrd
      rmblcc rmblsplit.3 rmblbnd.1 rmblbnd.2 rmblbnd.3 rmblbnd.4 rmblbnd.5
      rmblfour eqbrtrd $.
$}

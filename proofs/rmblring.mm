${
  $d t A $.
  $d t B $.
  $( Equal starting coordinates give equal integrals over these square
    boundaries. $)
  rmblceq $p |- ( A = B -> ( ( S. ( A [,] ( A + R ) ) ( F ` ( t + ( _i x. A )
    ) ) _d t - S. ( A [,] ( A + R ) ) ( F ` ( t + ( _i x. ( A + R ) ) ) ) _d t
    ) + ( _i x. ( S. ( A [,] ( A + R ) ) ( F ` ( ( A + R ) + ( _i x. t ) ) )
    _d t - S. ( A [,] ( A + R ) ) ( F ` ( A + ( _i x. t ) ) ) _d t ) ) ) = ( (
    S. ( B [,] ( B + R ) ) ( F ` ( t + ( _i x. B ) ) ) _d t - S. ( B [,] ( B +
    R ) ) ( F ` ( t + ( _i x. ( B + R ) ) ) ) _d t ) + ( _i x. ( S. ( B [,] (
    B + R ) ) ( F ` ( ( B + R ) + ( _i x. t ) ) ) _d t - S. ( B [,] ( B + R )
    ) ( F ` ( B + ( _i x. t ) ) ) _d t ) ) ) ) $=
    cA cB wceq vt cA cA cR caddc co cicc co vt cv ci cA cmul co caddc co cF
      cfv citg vt cA cA cR caddc co cicc co vt cv ci cA cR caddc co cmul co
      caddc co cF cfv citg vt cA cA cR caddc co cicc co cA cR caddc co ci vt
      cv cmul co caddc co cF cfv citg vt cA cA cR caddc co cicc co cA ci vt cv
      cmul co caddc co cF cfv citg vt cB cB cR caddc co cicc co vt cv ci cB
      cmul co caddc co cF cfv citg vt cB cB cR caddc co cicc co vt cv ci cB cR
      caddc co cmul co caddc co cF cfv citg vt cB cB cR caddc co cicc co cB cR
      caddc co ci vt cv cmul co caddc co cF cfv citg vt cB cB cR caddc co cicc
      co cB ci vt cv cmul co caddc co cF cfv citg cA cB wceq vt cA cA cR caddc
      co cicc co cB cB cR caddc co cicc co vt cv ci cA cmul co caddc co cF cfv
      vt cv ci cB cmul co caddc co cF cfv cA cB wceq cA cB cA cR caddc co cB
      cR caddc co cicc cA cB wceq id cA cB cR caddc oveq1 oveq12d cA cB wceq
      vt cv ci cA cmul co caddc co vt cv ci cB cmul co caddc co cF cA cB wceq
      ci cA cmul co ci cB cmul co vt cv caddc cA cB wceq cA cB ci cmul cA cB
      wceq id oveq2d oveq2d fveq2d itgeq12sdv cA cB wceq vt cA cA cR caddc co
      cicc co cB cB cR caddc co cicc co vt cv ci cA cR caddc co cmul co caddc
      co cF cfv vt cv ci cB cR caddc co cmul co caddc co cF cfv cA cB wceq cA
      cB cA cR caddc co cB cR caddc co cicc cA cB wceq id cA cB cR caddc oveq1
      oveq12d cA cB wceq vt cv ci cA cR caddc co cmul co caddc co vt cv ci cB
      cR caddc co cmul co caddc co cF cA cB wceq ci cA cR caddc co cmul co ci
      cB cR caddc co cmul co vt cv caddc cA cB wceq cA cR caddc co cB cR caddc
      co ci cmul cA cB cR caddc oveq1 oveq2d oveq2d fveq2d itgeq12sdv cA cB
      wceq vt cA cA cR caddc co cicc co cB cB cR caddc co cicc co cA cR caddc
      co ci vt cv cmul co caddc co cF cfv cB cR caddc co ci vt cv cmul co
      caddc co cF cfv cA cB wceq cA cB cA cR caddc co cB cR caddc co cicc cA
      cB wceq id cA cB cR caddc oveq1 oveq12d cA cB wceq cA cR caddc co ci vt
      cv cmul co caddc co cB cR caddc co ci vt cv cmul co caddc co cF cA cB
      wceq cA cR caddc co cB cR caddc co ci vt cv cmul co caddc cA cB cR caddc
      oveq1 oveq1d fveq2d itgeq12sdv cA cB wceq vt cA cA cR caddc co cicc co
      cB cB cR caddc co cicc co cA ci vt cv cmul co caddc co cF cfv cB ci vt
      cv cmul co caddc co cF cfv cA cB wceq cA cB cA cR caddc co cB cR caddc
      co cicc cA cB wceq id cA cB cR caddc oveq1 oveq12d cA cB wceq cA ci vt
      cv cmul co caddc co cB ci vt cv cmul co caddc co cF cA cB wceq cA cB ci
      vt cv cmul co caddc cA cB wceq id oveq1d fveq2d itgeq12sdv rmbloreq $.
$}

${
  $d t z $.
  $d t F $.
  $d t A $.
  $d t H $.
  $d t T $.
  $d t X $.
  $d t Y $.
  $d z X $.
  $d z Y $.
  $d z H $.
  rmblouter3.1 $e |- ( ph -> X e. RR ) $.
  rmblouter3.2 $e |- ( ph -> Y e. RR ) $.
  rmblouter3.3 $e |- ( ph -> H e. RR+ ) $.
  rmblouter3.4 $e |- ( ph -> ( ( H + H ) + H ) = T ) $.
  rmblouter3.5 $e |- ( ph -> F e. ( A -cn-> CC ) ) $.
  rmblouter3.6 $e |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( X [,] ( X + H ) )
    /\ ( Im ` z ) e. ( Y [,] ( Y + H ) ) ) } C_ A ) $.
  rmblouter3.7 $e |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( ( X + H ) [,] ( ( X
    + H ) + H ) ) /\ ( Im ` z ) e. ( Y [,] ( Y + H ) ) ) } C_ A ) $.
  rmblouter3.8 $e |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( ( ( X + H ) + H )
    [,] ( ( ( X + H ) + H ) + H ) ) /\ ( Im ` z ) e. ( Y [,] ( Y + H ) ) ) }
    C_ A ) $.
  rmblouter3.9 $e |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( X [,] ( X + H ) )
    /\ ( Im ` z ) e. ( ( Y + H ) [,] ( ( Y + H ) + H ) ) ) } C_ A ) $.
  rmblouter3.10 $e |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( ( ( X + H ) + H )
    [,] ( ( ( X + H ) + H ) + H ) ) /\ ( Im ` z ) e. ( ( Y + H ) [,] ( ( Y + H
    ) + H ) ) ) } C_ A ) $.
  rmblouter3.11 $e |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( X [,] ( X + H ) )
    /\ ( Im ` z ) e. ( ( ( Y + H ) + H ) [,] ( ( ( Y + H ) + H ) + H ) ) ) }
    C_ A ) $.
  rmblouter3.12 $e |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( ( X + H ) [,] ( (
    X + H ) + H ) ) /\ ( Im ` z ) e. ( ( ( Y + H ) + H ) [,] ( ( ( Y + H ) + H
    ) + H ) ) ) } C_ A ) $.
  rmblouter3.13 $e |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( ( ( X + H ) + H )
    [,] ( ( ( X + H ) + H ) + H ) ) /\ ( Im ` z ) e. ( ( ( Y + H ) + H ) [,] (
    ( ( Y + H ) + H ) + H ) ) ) } C_ A ) $.
  $( Split all four edges into thirds using continuity only on the eight outer
    closed squares. $)
  rmblouter3 $p |- ( ph -> ( ( S. ( X [,] ( X + T ) ) ( F ` ( t + ( _i x. Y )
    ) ) _d t - S. ( X [,] ( X + T ) ) ( F ` ( t + ( _i x. ( Y + T ) ) ) ) _d t
    ) + ( _i x. ( S. ( Y [,] ( Y + T ) ) ( F ` ( ( X + T ) + ( _i x. t ) ) )
    _d t - S. ( Y [,] ( Y + T ) ) ( F ` ( X + ( _i x. t ) ) ) _d t ) ) ) = ( (
    ( ( S. ( X [,] ( X + H ) ) ( F ` ( t + ( _i x. Y ) ) ) _d t + S. ( ( X + H
    ) [,] ( ( X + H ) + H ) ) ( F ` ( t + ( _i x. Y ) ) ) _d t ) + S. ( ( ( X
    + H ) + H ) [,] ( ( ( X + H ) + H ) + H ) ) ( F ` ( t + ( _i x. Y ) ) ) _d
    t ) - ( ( S. ( X [,] ( X + H ) ) ( F ` ( t + ( _i x. ( ( ( Y + H ) + H ) +
    H ) ) ) ) _d t + S. ( ( X + H ) [,] ( ( X + H ) + H ) ) ( F ` ( t + ( _i
    x. ( ( ( Y + H ) + H ) + H ) ) ) ) _d t ) + S. ( ( ( X + H ) + H ) [,] ( (
    ( X + H ) + H ) + H ) ) ( F ` ( t + ( _i x. ( ( ( Y + H ) + H ) + H ) ) )
    ) _d t ) ) + ( _i x. ( ( ( S. ( Y [,] ( Y + H ) ) ( F ` ( ( ( ( X + H ) +
    H ) + H ) + ( _i x. t ) ) ) _d t + S. ( ( Y + H ) [,] ( ( Y + H ) + H ) )
    ( F ` ( ( ( ( X + H ) + H ) + H ) + ( _i x. t ) ) ) _d t ) + S. ( ( ( Y +
    H ) + H ) [,] ( ( ( Y + H ) + H ) + H ) ) ( F ` ( ( ( ( X + H ) + H ) + H
    ) + ( _i x. t ) ) ) _d t ) - ( ( S. ( Y [,] ( Y + H ) ) ( F ` ( X + ( _i
    x. t ) ) ) _d t + S. ( ( Y + H ) [,] ( ( Y + H ) + H ) ) ( F ` ( X + ( _i
    x. t ) ) ) _d t ) + S. ( ( ( Y + H ) + H ) [,] ( ( ( Y + H ) + H ) + H ) )
    ( F ` ( X + ( _i x. t ) ) ) _d t ) ) ) ) ) $=
    wph vt cX cX cT caddc co cicc co vt cv ci cY cmul co caddc co cF cfv citg
      vt cX cX cT caddc co cicc co vt cv ci cY cT caddc co cmul co caddc co cF
      cfv citg vt cY cY cT caddc co cicc co cX cT caddc co ci vt cv cmul co
      caddc co cF cfv citg vt cY cY cT caddc co cicc co cX ci vt cv cmul co
      caddc co cF cfv citg vt cX cX cH caddc co cicc co vt cv ci cY cmul co
      caddc co cF cfv citg vt cX cH caddc co cX cH caddc co cH caddc co cicc
      co vt cv ci cY cmul co caddc co cF cfv citg caddc co vt cX cH caddc co
      cH caddc co cX cH caddc co cH caddc co cH caddc co cicc co vt cv ci cY
      cmul co caddc co cF cfv citg caddc co vt cX cX cH caddc co cicc co vt cv
      ci cY cH caddc co cH caddc co cH caddc co cmul co caddc co cF cfv citg
      vt cX cH caddc co cX cH caddc co cH caddc co cicc co vt cv ci cY cH
      caddc co cH caddc co cH caddc co cmul co caddc co cF cfv citg caddc co
      vt cX cH caddc co cH caddc co cX cH caddc co cH caddc co cH caddc co
      cicc co vt cv ci cY cH caddc co cH caddc co cH caddc co cmul co caddc co
      cF cfv citg caddc co vt cY cY cH caddc co cicc co cX cH caddc co cH
      caddc co cH caddc co ci vt cv cmul co caddc co cF cfv citg vt cY cH
      caddc co cY cH caddc co cH caddc co cicc co cX cH caddc co cH caddc co
      cH caddc co ci vt cv cmul co caddc co cF cfv citg caddc co vt cY cH
      caddc co cH caddc co cY cH caddc co cH caddc co cH caddc co cicc co cX
      cH caddc co cH caddc co cH caddc co ci vt cv cmul co caddc co cF cfv
      citg caddc co vt cY cY cH caddc co cicc co cX ci vt cv cmul co caddc co
      cF cfv citg vt cY cH caddc co cY cH caddc co cH caddc co cicc co cX ci
      vt cv cmul co caddc co cF cfv citg caddc co vt cY cH caddc co cH caddc
      co cY cH caddc co cH caddc co cH caddc co cicc co cX ci vt cv cmul co
      caddc co cF cfv citg caddc co wph vt cT cF cH cX cY rmblouter3.1
      rmblouter3.3 rmblouter3.4 wph vz vt cA cH cF cX cY rmblouter3.1
      rmblouter3.2 rmblouter3.3 rmblouter3.5 rmblouter3.6 rmexedge1 wph vz vt
      cA cH cF cX cH caddc co cY wph cX cH rmblouter3.1 wph cH rmblouter3.3
      rpred readdcld rmblouter3.2 rmblouter3.3 rmblouter3.5 rmblouter3.7
      rmexedge1 wph vz vt cA cH cF cX cH caddc co cH caddc co cY wph cX cH
      caddc co cH wph cX cH rmblouter3.1 wph cH rmblouter3.3 rpred readdcld
      wph cH rmblouter3.3 rpred readdcld rmblouter3.2 rmblouter3.3
      rmblouter3.5 rmblouter3.8 rmexedge1 rmbltrih wph vt cX cX cT caddc co
      cicc co vt cv ci cY cH caddc co cH caddc co cH caddc co cmul co caddc co
      cF cfv citg vt cX cX cT caddc co cicc co vt cv ci cY cT caddc co cmul co
      caddc co cF cfv citg vt cX cX cH caddc co cicc co vt cv ci cY cH caddc
      co cH caddc co cH caddc co cmul co caddc co cF cfv citg vt cX cH caddc
      co cX cH caddc co cH caddc co cicc co vt cv ci cY cH caddc co cH caddc
      co cH caddc co cmul co caddc co cF cfv citg caddc co vt cX cH caddc co
      cH caddc co cX cH caddc co cH caddc co cH caddc co cicc co vt cv ci cY
      cH caddc co cH caddc co cH caddc co cmul co caddc co cF cfv citg caddc
      co wph cY cH caddc co cH caddc co cH caddc co cY cT caddc co wceq vt cX
      cX cT caddc co cicc co vt cv ci cY cH caddc co cH caddc co cH caddc co
      cmul co caddc co cF cfv citg vt cX cX cT caddc co cicc co vt cv ci cY cT
      caddc co cmul co caddc co cF cfv citg wceq wph cT cH cY rmblouter3.2
      rmblouter3.3 rmblouter3.4 rmbltripos vt cY cH caddc co cH caddc co cH
      caddc co cY cT caddc co cT cF cX rmblheq syl wph vt cT cF cH cX cY cH
      caddc co cH caddc co cH caddc co rmblouter3.1 rmblouter3.3 rmblouter3.4
      wph vz vt cA cH cF cX cY cH caddc co cH caddc co rmblouter3.1 wph cY cH
      caddc co cH wph cY cH rmblouter3.2 wph cH rmblouter3.3 rpred readdcld
      wph cH rmblouter3.3 rpred readdcld rmblouter3.3 rmblouter3.5
      rmblouter3.11 rmexedge2 wph vz vt cA cH cF cX cH caddc co cY cH caddc co
      cH caddc co wph cX cH rmblouter3.1 wph cH rmblouter3.3 rpred readdcld
      wph cY cH caddc co cH wph cY cH rmblouter3.2 wph cH rmblouter3.3 rpred
      readdcld wph cH rmblouter3.3 rpred readdcld rmblouter3.3 rmblouter3.5
      rmblouter3.12 rmexedge2 wph vz vt cA cH cF cX cH caddc co cH caddc co cY
      cH caddc co cH caddc co wph cX cH caddc co cH wph cX cH rmblouter3.1 wph
      cH rmblouter3.3 rpred readdcld wph cH rmblouter3.3 rpred readdcld wph cY
      cH caddc co cH wph cY cH rmblouter3.2 wph cH rmblouter3.3 rpred readdcld
      wph cH rmblouter3.3 rpred readdcld rmblouter3.3 rmblouter3.5
      rmblouter3.13 rmexedge2 rmbltrih eqtr3d wph vt cY cY cT caddc co cicc co
      cX cH caddc co cH caddc co cH caddc co ci vt cv cmul co caddc co cF cfv
      citg vt cY cY cT caddc co cicc co cX cT caddc co ci vt cv cmul co caddc
      co cF cfv citg vt cY cY cH caddc co cicc co cX cH caddc co cH caddc co
      cH caddc co ci vt cv cmul co caddc co cF cfv citg vt cY cH caddc co cY
      cH caddc co cH caddc co cicc co cX cH caddc co cH caddc co cH caddc co
      ci vt cv cmul co caddc co cF cfv citg caddc co vt cY cH caddc co cH
      caddc co cY cH caddc co cH caddc co cH caddc co cicc co cX cH caddc co
      cH caddc co cH caddc co ci vt cv cmul co caddc co cF cfv citg caddc co
      wph cX cH caddc co cH caddc co cH caddc co cX cT caddc co wceq vt cY cY
      cT caddc co cicc co cX cH caddc co cH caddc co cH caddc co ci vt cv cmul
      co caddc co cF cfv citg vt cY cY cT caddc co cicc co cX cT caddc co ci
      vt cv cmul co caddc co cF cfv citg wceq wph cT cH cX rmblouter3.1
      rmblouter3.3 rmblouter3.4 rmbltripos vt cX cH caddc co cH caddc co cH
      caddc co cX cT caddc co cT cF cY rmblveq syl wph vt cT cF cH cY cX cH
      caddc co cH caddc co cH caddc co rmblouter3.2 rmblouter3.3 rmblouter3.4
      wph vz vt cA cH cF cX cH caddc co cH caddc co cY wph cX cH caddc co cH
      wph cX cH rmblouter3.1 wph cH rmblouter3.3 rpred readdcld wph cH
      rmblouter3.3 rpred readdcld rmblouter3.2 rmblouter3.3 rmblouter3.5
      rmblouter3.8 rmexedge3 wph vz vt cA cH cF cX cH caddc co cH caddc co cY
      cH caddc co wph cX cH caddc co cH wph cX cH rmblouter3.1 wph cH
      rmblouter3.3 rpred readdcld wph cH rmblouter3.3 rpred readdcld wph cY cH
      rmblouter3.2 wph cH rmblouter3.3 rpred readdcld rmblouter3.3
      rmblouter3.5 rmblouter3.10 rmexedge3 wph vz vt cA cH cF cX cH caddc co
      cH caddc co cY cH caddc co cH caddc co wph cX cH caddc co cH wph cX cH
      rmblouter3.1 wph cH rmblouter3.3 rpred readdcld wph cH rmblouter3.3
      rpred readdcld wph cY cH caddc co cH wph cY cH rmblouter3.2 wph cH
      rmblouter3.3 rpred readdcld wph cH rmblouter3.3 rpred readdcld
      rmblouter3.3 rmblouter3.5 rmblouter3.13 rmexedge3 rmbltriv eqtr3d wph vt
      cT cF cH cY cX rmblouter3.2 rmblouter3.3 rmblouter3.4 wph vz vt cA cH cF
      cX cY rmblouter3.1 rmblouter3.2 rmblouter3.3 rmblouter3.5 rmblouter3.6
      rmexedge4 wph vz vt cA cH cF cX cY cH caddc co rmblouter3.1 wph cY cH
      rmblouter3.2 wph cH rmblouter3.3 rpred readdcld rmblouter3.3
      rmblouter3.5 rmblouter3.9 rmexedge4 wph vz vt cA cH cF cX cY cH caddc co
      cH caddc co rmblouter3.1 wph cY cH caddc co cH wph cY cH rmblouter3.2
      wph cH rmblouter3.3 rpred readdcld wph cH rmblouter3.3 rpred readdcld
      rmblouter3.3 rmblouter3.5 rmblouter3.11 rmexedge4 rmbltriv rmbloreq $.
  rmblring.1 $e |- ( ph -> ( ( S. ( X [,] ( X + H ) ) ( F ` ( t + ( _i x. Y )
    ) ) _d t - S. ( X [,] ( X + H ) ) ( F ` ( t + ( _i x. ( Y + H ) ) ) ) _d t
    ) + ( _i x. ( S. ( Y [,] ( Y + H ) ) ( F ` ( ( X + H ) + ( _i x. t ) ) )
    _d t - S. ( Y [,] ( Y + H ) ) ( F ` ( X + ( _i x. t ) ) ) _d t ) ) ) = 0 )
    $.
  rmblring.2 $e |- ( ph -> ( ( S. ( ( X + H ) [,] ( ( X + H ) + H ) ) ( F ` (
    t + ( _i x. Y ) ) ) _d t - S. ( ( X + H ) [,] ( ( X + H ) + H ) ) ( F ` (
    t + ( _i x. ( Y + H ) ) ) ) _d t ) + ( _i x. ( S. ( Y [,] ( Y + H ) ) ( F
    ` ( ( ( X + H ) + H ) + ( _i x. t ) ) ) _d t - S. ( Y [,] ( Y + H ) ) ( F
    ` ( ( X + H ) + ( _i x. t ) ) ) _d t ) ) ) = 0 ) $.
  rmblring.3 $e |- ( ph -> ( ( S. ( ( ( X + H ) + H ) [,] ( ( ( X + H ) + H )
    + H ) ) ( F ` ( t + ( _i x. Y ) ) ) _d t - S. ( ( ( X + H ) + H ) [,] ( (
    ( X + H ) + H ) + H ) ) ( F ` ( t + ( _i x. ( Y + H ) ) ) ) _d t ) + ( _i
    x. ( S. ( Y [,] ( Y + H ) ) ( F ` ( ( ( ( X + H ) + H ) + H ) + ( _i x. t
    ) ) ) _d t - S. ( Y [,] ( Y + H ) ) ( F ` ( ( ( X + H ) + H ) + ( _i x. t
    ) ) ) _d t ) ) ) = 0 ) $.
  rmblring.4 $e |- ( ph -> ( ( S. ( X [,] ( X + H ) ) ( F ` ( t + ( _i x. ( Y
    + H ) ) ) ) _d t - S. ( X [,] ( X + H ) ) ( F ` ( t + ( _i x. ( ( Y + H )
    + H ) ) ) ) _d t ) + ( _i x. ( S. ( ( Y + H ) [,] ( ( Y + H ) + H ) ) ( F
    ` ( ( X + H ) + ( _i x. t ) ) ) _d t - S. ( ( Y + H ) [,] ( ( Y + H ) + H
    ) ) ( F ` ( X + ( _i x. t ) ) ) _d t ) ) ) = 0 ) $.
  rmblring.5 $e |- ( ph -> ( ( S. ( ( ( X + H ) + H ) [,] ( ( ( X + H ) + H )
    + H ) ) ( F ` ( t + ( _i x. ( Y + H ) ) ) ) _d t - S. ( ( ( X + H ) + H )
    [,] ( ( ( X + H ) + H ) + H ) ) ( F ` ( t + ( _i x. ( ( Y + H ) + H ) ) )
    ) _d t ) + ( _i x. ( S. ( ( Y + H ) [,] ( ( Y + H ) + H ) ) ( F ` ( ( ( (
    X + H ) + H ) + H ) + ( _i x. t ) ) ) _d t - S. ( ( Y + H ) [,] ( ( Y + H
    ) + H ) ) ( F ` ( ( ( X + H ) + H ) + ( _i x. t ) ) ) _d t ) ) ) = 0 ) $.
  rmblring.6 $e |- ( ph -> ( ( S. ( X [,] ( X + H ) ) ( F ` ( t + ( _i x. ( (
    Y + H ) + H ) ) ) ) _d t - S. ( X [,] ( X + H ) ) ( F ` ( t + ( _i x. ( (
    ( Y + H ) + H ) + H ) ) ) ) _d t ) + ( _i x. ( S. ( ( ( Y + H ) + H ) [,]
    ( ( ( Y + H ) + H ) + H ) ) ( F ` ( ( X + H ) + ( _i x. t ) ) ) _d t - S.
    ( ( ( Y + H ) + H ) [,] ( ( ( Y + H ) + H ) + H ) ) ( F ` ( X + ( _i x. t
    ) ) ) _d t ) ) ) = 0 ) $.
  rmblring.7 $e |- ( ph -> ( ( S. ( ( X + H ) [,] ( ( X + H ) + H ) ) ( F ` (
    t + ( _i x. ( ( Y + H ) + H ) ) ) ) _d t - S. ( ( X + H ) [,] ( ( X + H )
    + H ) ) ( F ` ( t + ( _i x. ( ( ( Y + H ) + H ) + H ) ) ) ) _d t ) + ( _i
    x. ( S. ( ( ( Y + H ) + H ) [,] ( ( ( Y + H ) + H ) + H ) ) ( F ` ( ( ( X
    + H ) + H ) + ( _i x. t ) ) ) _d t - S. ( ( ( Y + H ) + H ) [,] ( ( ( Y +
    H ) + H ) + H ) ) ( F ` ( ( X + H ) + ( _i x. t ) ) ) _d t ) ) ) = 0 ) $.
  rmblring.8 $e |- ( ph -> ( ( S. ( ( ( X + H ) + H ) [,] ( ( ( X + H ) + H )
    + H ) ) ( F ` ( t + ( _i x. ( ( Y + H ) + H ) ) ) ) _d t - S. ( ( ( X + H
    ) + H ) [,] ( ( ( X + H ) + H ) + H ) ) ( F ` ( t + ( _i x. ( ( ( Y + H )
    + H ) + H ) ) ) ) _d t ) + ( _i x. ( S. ( ( ( Y + H ) + H ) [,] ( ( ( Y +
    H ) + H ) + H ) ) ( F ` ( ( ( ( X + H ) + H ) + H ) + ( _i x. t ) ) ) _d t
    - S. ( ( ( Y + H ) + H ) [,] ( ( ( Y + H ) + H ) + H ) ) ( F ` ( ( ( X + H
    ) + H ) + ( _i x. t ) ) ) _d t ) ) ) = 0 ) $.
  $( Removal of eight squares of zero integral leaves just the central square.
    No hypothesis on the interior of that square is needed. $)
  rmblring $p |- ( ph -> ( ( S. ( X [,] ( X + T ) ) ( F ` ( t + ( _i x. Y ) )
    ) _d t - S. ( X [,] ( X + T ) ) ( F ` ( t + ( _i x. ( Y + T ) ) ) ) _d t )
    + ( _i x. ( S. ( Y [,] ( Y + T ) ) ( F ` ( ( X + T ) + ( _i x. t ) ) ) _d
    t - S. ( Y [,] ( Y + T ) ) ( F ` ( X + ( _i x. t ) ) ) _d t ) ) ) = ( ( S.
    ( ( X + H ) [,] ( ( X + H ) + H ) ) ( F ` ( t + ( _i x. ( Y + H ) ) ) ) _d
    t - S. ( ( X + H ) [,] ( ( X + H ) + H ) ) ( F ` ( t + ( _i x. ( ( Y + H )
    + H ) ) ) ) _d t ) + ( _i x. ( S. ( ( Y + H ) [,] ( ( Y + H ) + H ) ) ( F
    ` ( ( ( X + H ) + H ) + ( _i x. t ) ) ) _d t - S. ( ( Y + H ) [,] ( ( Y +
    H ) + H ) ) ( F ` ( ( X + H ) + ( _i x. t ) ) ) _d t ) ) ) ) $=
    wph vt cX cX cT caddc co cicc co vt cv ci cY cmul co caddc co cF cfv citg
      vt cX cX cT caddc co cicc co vt cv ci cY cT caddc co cmul co caddc co cF
      cfv citg cmin co ci vt cY cY cT caddc co cicc co cX cT caddc co ci vt cv
      cmul co caddc co cF cfv citg vt cY cY cT caddc co cicc co cX ci vt cv
      cmul co caddc co cF cfv citg cmin co cmul co caddc co vt cX cX cH caddc
      co cicc co vt cv ci cY cmul co caddc co cF cfv citg vt cX cH caddc co cX
      cH caddc co cH caddc co cicc co vt cv ci cY cmul co caddc co cF cfv citg
      caddc co vt cX cH caddc co cH caddc co cX cH caddc co cH caddc co cH
      caddc co cicc co vt cv ci cY cmul co caddc co cF cfv citg caddc co vt cX
      cX cH caddc co cicc co vt cv ci cY cH caddc co cH caddc co cH caddc co
      cmul co caddc co cF cfv citg vt cX cH caddc co cX cH caddc co cH caddc
      co cicc co vt cv ci cY cH caddc co cH caddc co cH caddc co cmul co caddc
      co cF cfv citg caddc co vt cX cH caddc co cH caddc co cX cH caddc co cH
      caddc co cH caddc co cicc co vt cv ci cY cH caddc co cH caddc co cH
      caddc co cmul co caddc co cF cfv citg caddc co cmin co ci vt cY cY cH
      caddc co cicc co cX cH caddc co cH caddc co cH caddc co ci vt cv cmul co
      caddc co cF cfv citg vt cY cH caddc co cY cH caddc co cH caddc co cicc
      co cX cH caddc co cH caddc co cH caddc co ci vt cv cmul co caddc co cF
      cfv citg caddc co vt cY cH caddc co cH caddc co cY cH caddc co cH caddc
      co cH caddc co cicc co cX cH caddc co cH caddc co cH caddc co ci vt cv
      cmul co caddc co cF cfv citg caddc co vt cY cY cH caddc co cicc co cX ci
      vt cv cmul co caddc co cF cfv citg vt cY cH caddc co cY cH caddc co cH
      caddc co cicc co cX ci vt cv cmul co caddc co cF cfv citg caddc co vt cY
      cH caddc co cH caddc co cY cH caddc co cH caddc co cH caddc co cicc co
      cX ci vt cv cmul co caddc co cF cfv citg caddc co cmin co cmul co caddc
      co vt cX cH caddc co cX cH caddc co cH caddc co cicc co vt cv ci cY cH
      caddc co cmul co caddc co cF cfv citg vt cX cH caddc co cX cH caddc co
      cH caddc co cicc co vt cv ci cY cH caddc co cH caddc co cmul co caddc co
      cF cfv citg cmin co ci vt cY cH caddc co cY cH caddc co cH caddc co cicc
      co cX cH caddc co cH caddc co ci vt cv cmul co caddc co cF cfv citg vt
      cY cH caddc co cY cH caddc co cH caddc co cicc co cX cH caddc co ci vt
      cv cmul co caddc co cF cfv citg cmin co cmul co caddc co wph vz vt cA cT
      cF cH cX cY rmblouter3.1 rmblouter3.2 rmblouter3.3 rmblouter3.4
      rmblouter3.5 rmblouter3.6 rmblouter3.7 rmblouter3.8 rmblouter3.9
      rmblouter3.10 rmblouter3.11 rmblouter3.12 rmblouter3.13 rmblouter3 wph
      vt cX cX cH caddc co cicc co vt cv ci cY cmul co caddc co cF cfv citg vt
      cX cH caddc co cX cH caddc co cH caddc co cicc co vt cv ci cY cmul co
      caddc co cF cfv citg vt cX cH caddc co cH caddc co cX cH caddc co cH
      caddc co cH caddc co cicc co vt cv ci cY cmul co caddc co cF cfv citg vt
      cX cX cH caddc co cicc co vt cv ci cY cH caddc co cmul co caddc co cF
      cfv citg vt cY cY cH caddc co cicc co cX cH caddc co cH caddc co cH
      caddc co ci vt cv cmul co caddc co cF cfv citg vt cY cH caddc co cY cH
      caddc co cH caddc co cicc co cX ci vt cv cmul co caddc co cF cfv citg vt
      cY cH caddc co cY cH caddc co cH caddc co cicc co cX cH caddc co ci vt
      cv cmul co caddc co cF cfv citg vt cY cH caddc co cY cH caddc co cH
      caddc co cicc co cX cH caddc co cH caddc co ci vt cv cmul co caddc co cF
      cfv citg vt cY cH caddc co cY cH caddc co cH caddc co cicc co cX cH
      caddc co cH caddc co cH caddc co ci vt cv cmul co caddc co cF cfv citg
      vt cY cH caddc co cH caddc co cY cH caddc co cH caddc co cH caddc co
      cicc co cX ci vt cv cmul co caddc co cF cfv citg vt cX cH caddc co cX cH
      caddc co cH caddc co cicc co vt cv ci cY cH caddc co cmul co caddc co cF
      cfv citg vt cX cH caddc co cH caddc co cX cH caddc co cH caddc co cH
      caddc co cicc co vt cv ci cY cH caddc co cmul co caddc co cF cfv citg vt
      cX cX cH caddc co cicc co vt cv ci cY cH caddc co cH caddc co cmul co
      caddc co cF cfv citg vt cX cH caddc co cX cH caddc co cH caddc co cicc
      co vt cv ci cY cH caddc co cH caddc co cmul co caddc co cF cfv citg vt
      cX cH caddc co cH caddc co cX cH caddc co cH caddc co cH caddc co cicc
      co vt cv ci cY cH caddc co cH caddc co cmul co caddc co cF cfv citg vt
      cX cX cH caddc co cicc co vt cv ci cY cH caddc co cH caddc co cH caddc
      co cmul co caddc co cF cfv citg vt cX cH caddc co cX cH caddc co cH
      caddc co cicc co vt cv ci cY cH caddc co cH caddc co cH caddc co cmul co
      caddc co cF cfv citg vt cX cH caddc co cH caddc co cX cH caddc co cH
      caddc co cH caddc co cicc co vt cv ci cY cH caddc co cH caddc co cH
      caddc co cmul co caddc co cF cfv citg vt cY cY cH caddc co cicc co cX ci
      vt cv cmul co caddc co cF cfv citg vt cY cY cH caddc co cicc co cX cH
      caddc co ci vt cv cmul co caddc co cF cfv citg vt cY cY cH caddc co cicc
      co cX cH caddc co cH caddc co ci vt cv cmul co caddc co cF cfv citg vt
      cY cH caddc co cH caddc co cY cH caddc co cH caddc co cH caddc co cicc
      co cX cH caddc co ci vt cv cmul co caddc co cF cfv citg vt cY cH caddc
      co cH caddc co cY cH caddc co cH caddc co cH caddc co cicc co cX cH
      caddc co cH caddc co ci vt cv cmul co caddc co cF cfv citg vt cY cH
      caddc co cH caddc co cY cH caddc co cH caddc co cH caddc co cicc co cX
      cH caddc co cH caddc co cH caddc co ci vt cv cmul co caddc co cF cfv
      citg wph vz vt cA cH cF cX cY rmblouter3.1 rmblouter3.2 rmblouter3.3
      rmblouter3.5 rmblouter3.6 rmexint1 wph vz vt cA cH cF cX cH caddc co cY
      wph cX cH rmblouter3.1 wph cH rmblouter3.3 rpred readdcld rmblouter3.2
      rmblouter3.3 rmblouter3.5 rmblouter3.7 rmexint1 wph vz vt cA cH cF cX cH
      caddc co cH caddc co cY wph cX cH caddc co cH wph cX cH rmblouter3.1 wph
      cH rmblouter3.3 rpred readdcld wph cH rmblouter3.3 rpred readdcld
      rmblouter3.2 rmblouter3.3 rmblouter3.5 rmblouter3.8 rmexint1 wph vz vt
      cA cH cF cX cY cH caddc co rmblouter3.1 wph cY cH rmblouter3.2 wph cH
      rmblouter3.3 rpred readdcld rmblouter3.3 rmblouter3.5 rmblouter3.9
      rmexint1 wph vz vt cA cH cF cX cH caddc co cY wph cX cH rmblouter3.1 wph
      cH rmblouter3.3 rpred readdcld rmblouter3.2 rmblouter3.3 rmblouter3.5
      rmblouter3.7 rmexint2 wph vz vt cA cH cF cX cH caddc co cH caddc co cY
      cH caddc co wph cX cH caddc co cH wph cX cH rmblouter3.1 wph cH
      rmblouter3.3 rpred readdcld wph cH rmblouter3.3 rpred readdcld wph cY cH
      rmblouter3.2 wph cH rmblouter3.3 rpred readdcld rmblouter3.3
      rmblouter3.5 rmblouter3.10 rmexint1 wph vz vt cA cH cF cX cY cH caddc co
      cH caddc co rmblouter3.1 wph cY cH caddc co cH wph cY cH rmblouter3.2
      wph cH rmblouter3.3 rpred readdcld wph cH rmblouter3.3 rpred readdcld
      rmblouter3.3 rmblouter3.5 rmblouter3.11 rmexint1 wph vz vt cA cH cF cX
      cH caddc co cY cH caddc co cH caddc co wph cX cH rmblouter3.1 wph cH
      rmblouter3.3 rpred readdcld wph cY cH caddc co cH wph cY cH rmblouter3.2
      wph cH rmblouter3.3 rpred readdcld wph cH rmblouter3.3 rpred readdcld
      rmblouter3.3 rmblouter3.5 rmblouter3.12 rmexint1 wph vz vt cA cH cF cX
      cH caddc co cH caddc co cY cH caddc co cH caddc co wph cX cH caddc co cH
      wph cX cH rmblouter3.1 wph cH rmblouter3.3 rpred readdcld wph cH
      rmblouter3.3 rpred readdcld wph cY cH caddc co cH wph cY cH rmblouter3.2
      wph cH rmblouter3.3 rpred readdcld wph cH rmblouter3.3 rpred readdcld
      rmblouter3.3 rmblouter3.5 rmblouter3.13 rmexint1 wph vz vt cA cH cF cX
      cY cH caddc co cH caddc co rmblouter3.1 wph cY cH caddc co cH wph cY cH
      rmblouter3.2 wph cH rmblouter3.3 rpred readdcld wph cH rmblouter3.3
      rpred readdcld rmblouter3.3 rmblouter3.5 rmblouter3.11 rmexint2 wph vz
      vt cA cH cF cX cH caddc co cY cH caddc co cH caddc co wph cX cH
      rmblouter3.1 wph cH rmblouter3.3 rpred readdcld wph cY cH caddc co cH
      wph cY cH rmblouter3.2 wph cH rmblouter3.3 rpred readdcld wph cH
      rmblouter3.3 rpred readdcld rmblouter3.3 rmblouter3.5 rmblouter3.12
      rmexint2 wph vz vt cA cH cF cX cH caddc co cH caddc co cY cH caddc co cH
      caddc co wph cX cH caddc co cH wph cX cH rmblouter3.1 wph cH
      rmblouter3.3 rpred readdcld wph cH rmblouter3.3 rpred readdcld wph cY cH
      caddc co cH wph cY cH rmblouter3.2 wph cH rmblouter3.3 rpred readdcld
      wph cH rmblouter3.3 rpred readdcld rmblouter3.3 rmblouter3.5
      rmblouter3.13 rmexint2 wph vz vt cA cH cF cX cY rmblouter3.1
      rmblouter3.2 rmblouter3.3 rmblouter3.5 rmblouter3.6 rmexint4 wph vz vt
      cA cH cF cX cH caddc co cY wph cX cH rmblouter3.1 wph cH rmblouter3.3
      rpred readdcld rmblouter3.2 rmblouter3.3 rmblouter3.5 rmblouter3.7
      rmexint4 wph vz vt cA cH cF cX cH caddc co cH caddc co cY wph cX cH
      caddc co cH wph cX cH rmblouter3.1 wph cH rmblouter3.3 rpred readdcld
      wph cH rmblouter3.3 rpred readdcld rmblouter3.2 rmblouter3.3
      rmblouter3.5 rmblouter3.8 rmexint4 wph vz vt cA cH cF cX cH caddc co cH
      caddc co cY wph cX cH caddc co cH wph cX cH rmblouter3.1 wph cH
      rmblouter3.3 rpred readdcld wph cH rmblouter3.3 rpred readdcld
      rmblouter3.2 rmblouter3.3 rmblouter3.5 rmblouter3.8 rmexint3 wph vz vt
      cA cH cF cX cY cH caddc co rmblouter3.1 wph cY cH rmblouter3.2 wph cH
      rmblouter3.3 rpred readdcld rmblouter3.3 rmblouter3.5 rmblouter3.9
      rmexint4 wph vz vt cA cH cF cX cY cH caddc co rmblouter3.1 wph cY cH
      rmblouter3.2 wph cH rmblouter3.3 rpred readdcld rmblouter3.3
      rmblouter3.5 rmblouter3.9 rmexint3 wph vz vt cA cH cF cX cH caddc co cH
      caddc co cY cH caddc co wph cX cH caddc co cH wph cX cH rmblouter3.1 wph
      cH rmblouter3.3 rpred readdcld wph cH rmblouter3.3 rpred readdcld wph cY
      cH rmblouter3.2 wph cH rmblouter3.3 rpred readdcld rmblouter3.3
      rmblouter3.5 rmblouter3.10 rmexint4 wph vz vt cA cH cF cX cH caddc co cH
      caddc co cY cH caddc co wph cX cH caddc co cH wph cX cH rmblouter3.1 wph
      cH rmblouter3.3 rpred readdcld wph cH rmblouter3.3 rpred readdcld wph cY
      cH rmblouter3.2 wph cH rmblouter3.3 rpred readdcld rmblouter3.3
      rmblouter3.5 rmblouter3.10 rmexint3 wph vz vt cA cH cF cX cY cH caddc co
      cH caddc co rmblouter3.1 wph cY cH caddc co cH wph cY cH rmblouter3.2
      wph cH rmblouter3.3 rpred readdcld wph cH rmblouter3.3 rpred readdcld
      rmblouter3.3 rmblouter3.5 rmblouter3.11 rmexint4 wph vz vt cA cH cF cX
      cH caddc co cY cH caddc co cH caddc co wph cX cH rmblouter3.1 wph cH
      rmblouter3.3 rpred readdcld wph cY cH caddc co cH wph cY cH rmblouter3.2
      wph cH rmblouter3.3 rpred readdcld wph cH rmblouter3.3 rpred readdcld
      rmblouter3.3 rmblouter3.5 rmblouter3.12 rmexint4 wph vz vt cA cH cF cX
      cH caddc co cH caddc co cY cH caddc co cH caddc co wph cX cH caddc co cH
      wph cX cH rmblouter3.1 wph cH rmblouter3.3 rpred readdcld wph cH
      rmblouter3.3 rpred readdcld wph cY cH caddc co cH wph cY cH rmblouter3.2
      wph cH rmblouter3.3 rpred readdcld wph cH rmblouter3.3 rpred readdcld
      rmblouter3.3 rmblouter3.5 rmblouter3.13 rmexint4 wph vz vt cA cH cF cX
      cH caddc co cH caddc co cY cH caddc co cH caddc co wph cX cH caddc co cH
      wph cX cH rmblouter3.1 wph cH rmblouter3.3 rpred readdcld wph cH
      rmblouter3.3 rpred readdcld wph cY cH caddc co cH wph cY cH rmblouter3.2
      wph cH rmblouter3.3 rpred readdcld wph cH rmblouter3.3 rpred readdcld
      rmblouter3.3 rmblouter3.5 rmblouter3.13 rmexint3 rmblring.1 rmblring.2
      rmblring.3 rmblring.4 rmblring.5 rmblring.6 rmblring.7 rmblring.8
      rmblhole eqtrd $.
$}

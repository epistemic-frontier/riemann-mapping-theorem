${
  $d x t $.
  $d x X $.
  $d x Y $.
  $d x R $.
  $d x F $.
  $d x M $.
  $d t X $.
  $d t Y $.
  $d t R $.
  $d t F $.
  $d t M $.
  $d x ph $.
  rmexbound4.1 $e |- ( ph -> X e. RR ) $.
  rmexbound4.2 $e |- ( ph -> Y e. RR ) $.
  rmexbound4.3 $e |- ( ph -> R e. RR+ ) $.
  rmexbound4.4 $e |- ( ph -> M e. RR ) $.
  rmexbound4.5 $e |- ( ph -> ( t e. ( X [,] ( X + R ) ) |-> ( F ` ( t + ( _i
    x. Y ) ) ) ) e. L^1 ) $.
  rmexbound4.6 $e |- ( ph -> ( t e. ( X [,] ( X + R ) ) |-> ( F ` ( t + ( _i
    x. ( Y + R ) ) ) ) ) e. L^1 ) $.
  rmexbound4.7 $e |- ( ph -> ( t e. ( Y [,] ( Y + R ) ) |-> ( F ` ( ( X + R )
    + ( _i x. t ) ) ) ) e. L^1 ) $.
  rmexbound4.8 $e |- ( ph -> ( t e. ( Y [,] ( Y + R ) ) |-> ( F ` ( X + ( _i
    x. t ) ) ) ) e. L^1 ) $.
  rmexbound4.9 $e |- ( ph -> A. t e. ( X [,] ( X + R ) ) ( abs ` ( F ` ( t + (
    _i x. Y ) ) ) ) <_ M ) $.
  rmexbound4.10 $e |- ( ph -> A. t e. ( X [,] ( X + R ) ) ( abs ` ( F ` ( t +
    ( _i x. ( Y + R ) ) ) ) ) <_ M ) $.
  rmexbound4.11 $e |- ( ph -> A. t e. ( Y [,] ( Y + R ) ) ( abs ` ( F ` ( ( X
    + R ) + ( _i x. t ) ) ) ) <_ M ) $.
  rmexbound4.12 $e |- ( ph -> A. t e. ( Y [,] ( Y + R ) ) ( abs ` ( F ` ( X +
    ( _i x. t ) ) ) ) <_ M ) $.
  $( A bound imposed separately on the four edges suffices. No integrability
    inside the square is assumed. $)
  rmexbound4 $p |- ( ph -> ( abs ` ( ( S. ( X [,] ( X + R ) ) ( F ` ( t + ( _i
    x. Y ) ) ) _d t - S. ( X [,] ( X + R ) ) ( F ` ( t + ( _i x. ( Y + R ) ) )
    ) _d t ) + ( _i x. ( S. ( Y [,] ( Y + R ) ) ( F ` ( ( X + R ) + ( _i x. t
    ) ) ) _d t - S. ( Y [,] ( Y + R ) ) ( F ` ( X + ( _i x. t ) ) ) _d t ) ) )
    ) <_ ( ( 4 x. R ) x. M ) ) $=
    wph vt cX cX cR caddc co cicc co vt cv ci cY cmul co caddc co cF cfv citg
      vt cX cX cR caddc co cicc co vt cv ci cY cR caddc co cmul co caddc co cF
      cfv citg vt cY cY cR caddc co cicc co cX cR caddc co ci vt cv cmul co
      caddc co cF cfv citg vt cY cY cR caddc co cicc co cX ci vt cv cmul co
      caddc co cF cfv citg cR cM wph cR rmexbound4.3 rpred rmexbound4.4 wph vx
      vt cR vt cv ci cY cmul co caddc co cF cM vx cv ci cY cmul co caddc co cX
      vt cv vx cv ci cY cmul co caddc oveq1 rmexbound4.1 rmexbound4.3
      rmexbound4.4 rmexbound4.5 rmexbound4.9 rmexipathcl wph vx vt cR vt cv ci
      cY cR caddc co cmul co caddc co cF cM vx cv ci cY cR caddc co cmul co
      caddc co cX vt cv vx cv ci cY cR caddc co cmul co caddc oveq1
      rmexbound4.1 rmexbound4.3 rmexbound4.4 rmexbound4.6 rmexbound4.10
      rmexipathcl wph vx vt cR cX cR caddc co ci vt cv cmul co caddc co cF cM
      cX cR caddc co ci vx cv cmul co caddc co cY vt cv vx cv wceq ci vt cv
      cmul co ci vx cv cmul co cX cR caddc co caddc vt cv vx cv ci cmul oveq2
      oveq2d rmexbound4.2 rmexbound4.3 rmexbound4.4 rmexbound4.7 rmexbound4.11
      rmexipathcl wph vx vt cR cX ci vt cv cmul co caddc co cF cM cX ci vx cv
      cmul co caddc co cY vt cv vx cv wceq ci vt cv cmul co ci vx cv cmul co
      cX caddc vt cv vx cv ci cmul oveq2 oveq2d rmexbound4.2 rmexbound4.3
      rmexbound4.4 rmexbound4.8 rmexbound4.12 rmexipathcl wph vx vt cR vt cv
      ci cY cmul co caddc co cF cM vx cv ci cY cmul co caddc co cX vt cv vx cv
      ci cY cmul co caddc oveq1 rmexbound4.1 rmexbound4.3 rmexbound4.4
      rmexbound4.5 rmexbound4.9 rmexipathabs wph vx vt cR vt cv ci cY cR caddc
      co cmul co caddc co cF cM vx cv ci cY cR caddc co cmul co caddc co cX vt
      cv vx cv ci cY cR caddc co cmul co caddc oveq1 rmexbound4.1 rmexbound4.3
      rmexbound4.4 rmexbound4.6 rmexbound4.10 rmexipathabs wph vx vt cR cX cR
      caddc co ci vt cv cmul co caddc co cF cM cX cR caddc co ci vx cv cmul co
      caddc co cY vt cv vx cv wceq ci vt cv cmul co ci vx cv cmul co cX cR
      caddc co caddc vt cv vx cv ci cmul oveq2 oveq2d rmexbound4.2
      rmexbound4.3 rmexbound4.4 rmexbound4.7 rmexbound4.11 rmexipathabs wph vx
      vt cR cX ci vt cv cmul co caddc co cF cM cX ci vx cv cmul co caddc co cY
      vt cv vx cv wceq ci vt cv cmul co ci vx cv cmul co cX caddc vt cv vx cv
      ci cmul oveq2 oveq2d rmexbound4.2 rmexbound4.3 rmexbound4.4 rmexbound4.8
      rmexbound4.12 rmexipathabs rmexorientb $.
$}

${
  $d t X $.
  $d t Y $.
  $d t R $.
  $d t F $.
  $d t A $.
  $d t M $.
  rmexcside.1 $e |- ( ph -> X e. RR ) $.
  rmexcside.2 $e |- ( ph -> Y e. RR ) $.
  rmexcside.3 $e |- ( ph -> R e. RR+ ) $.
  rmexcside.4 $e |- ( ph -> F e. ( A -cn-> CC ) ) $.
  rmexcside.5 $e |- ( ph -> A. t e. ( X [,] ( X + R ) ) ( t + ( _i x. Y ) ) e.
    A ) $.
  rmexcside.6 $e |- ( ph -> A. t e. ( X [,] ( X + R ) ) ( t + ( _i x. ( Y + R
    ) ) ) e. A ) $.
  rmexcside.7 $e |- ( ph -> A. t e. ( Y [,] ( Y + R ) ) ( ( X + R ) + ( _i x.
    t ) ) e. A ) $.
  rmexcside.8 $e |- ( ph -> A. t e. ( Y [,] ( Y + R ) ) ( X + ( _i x. t ) ) e.
    A ) $.
  $( Continuity on a set containing the four sides makes the contour integral
    complex. $)
  rmexcside $p |- ( ph -> ( ( S. ( X [,] ( X + R ) ) ( F ` ( t + ( _i x. Y ) )
    ) _d t - S. ( X [,] ( X + R ) ) ( F ` ( t + ( _i x. ( Y + R ) ) ) ) _d t )
    + ( _i x. ( S. ( Y [,] ( Y + R ) ) ( F ` ( ( X + R ) + ( _i x. t ) ) ) _d
    t - S. ( Y [,] ( Y + R ) ) ( F ` ( X + ( _i x. t ) ) ) _d t ) ) ) e. CC )
    $=
    wph vt cX cX cR caddc co cicc co vt cv ci cY cmul co caddc co cF cfv citg
      vt cX cX cR caddc co cicc co vt cv ci cY cR caddc co cmul co caddc co cF
      cfv citg cmin co ci vt cY cY cR caddc co cicc co cX cR caddc co ci vt cv
      cmul co caddc co cF cfv citg vt cY cY cR caddc co cicc co cX ci vt cv
      cmul co caddc co cF cfv citg cmin co cmul co wph vt cX cX cR caddc co
      cicc co vt cv ci cY cmul co caddc co cF cfv citg vt cX cX cR caddc co
      cicc co vt cv ci cY cR caddc co cmul co caddc co cF cfv citg wph vt cA
      cR cF cX cY rmexcside.1 rmexcside.2 rmexcside.3 rmexcside.4 rmexcside.5
      rmexpathih wph vt cA cR cF cX cY cR caddc co rmexcside.1 wph cY cR
      rmexcside.2 wph cR rmexcside.3 rpred readdcld rmexcside.3 rmexcside.4
      rmexcside.6 rmexpathih subcld wph ci vt cY cY cR caddc co cicc co cX cR
      caddc co ci vt cv cmul co caddc co cF cfv citg vt cY cY cR caddc co cicc
      co cX ci vt cv cmul co caddc co cF cfv citg cmin co ci cc wcel wph
      ax-icn a1i wph vt cY cY cR caddc co cicc co cX cR caddc co ci vt cv cmul
      co caddc co cF cfv citg vt cY cY cR caddc co cicc co cX ci vt cv cmul co
      caddc co cF cfv citg wph vt cA cR cF cX cR caddc co cY wph cX cR
      rmexcside.1 wph cR rmexcside.3 rpred readdcld rmexcside.2 rmexcside.3
      rmexcside.4 rmexcside.7 rmexpathiv wph vt cA cR cF cX cY rmexcside.1
      rmexcside.2 rmexcside.3 rmexcside.4 rmexcside.8 rmexpathiv subcld mulcld
      addcld $.
  rmexbside.1 $e |- ( ph -> M e. RR ) $.
  rmexbside.2 $e |- ( ph -> A. t e. ( X [,] ( X + R ) ) ( abs ` ( F ` ( t + (
    _i x. Y ) ) ) ) <_ M ) $.
  rmexbside.3 $e |- ( ph -> A. t e. ( X [,] ( X + R ) ) ( abs ` ( F ` ( t + (
    _i x. ( Y + R ) ) ) ) ) <_ M ) $.
  rmexbside.4 $e |- ( ph -> A. t e. ( Y [,] ( Y + R ) ) ( abs ` ( F ` ( ( X +
    R ) + ( _i x. t ) ) ) ) <_ M ) $.
  rmexbside.5 $e |- ( ph -> A. t e. ( Y [,] ( Y + R ) ) ( abs ` ( F ` ( X + (
    _i x. t ) ) ) ) <_ M ) $.
  $( The modulus of a contour integral is bounded by perimeter times the
    common bound on the sides. $)
  rmexbside $p |- ( ph -> ( abs ` ( ( S. ( X [,] ( X + R ) ) ( F ` ( t + ( _i
    x. Y ) ) ) _d t - S. ( X [,] ( X + R ) ) ( F ` ( t + ( _i x. ( Y + R ) ) )
    ) _d t ) + ( _i x. ( S. ( Y [,] ( Y + R ) ) ( F ` ( ( X + R ) + ( _i x. t
    ) ) ) _d t - S. ( Y [,] ( Y + R ) ) ( F ` ( X + ( _i x. t ) ) ) _d t ) ) )
    ) <_ ( ( 4 x. R ) x. M ) ) $=
    wph vt cR cF cM cX cY rmexcside.1 rmexcside.2 rmexcside.3 rmexbside.1 wph
      vt cA cR cF cX cY rmexcside.1 rmexcside.2 rmexcside.3 rmexcside.4
      rmexcside.5 rmexpathh wph vt cA cR cF cX cY cR caddc co rmexcside.1 wph
      cY cR rmexcside.2 wph cR rmexcside.3 rpred readdcld rmexcside.3
      rmexcside.4 rmexcside.6 rmexpathh wph vt cA cR cF cX cR caddc co cY wph
      cX cR rmexcside.1 wph cR rmexcside.3 rpred readdcld rmexcside.2
      rmexcside.3 rmexcside.4 rmexcside.7 rmexpathv wph vt cA cR cF cX cY
      rmexcside.1 rmexcside.2 rmexcside.3 rmexcside.4 rmexcside.8 rmexpathv
      rmexbside.2 rmexbside.3 rmexbside.4 rmexbside.5 rmexbound4 $.
$}

${
  $d x t $.
  $d x X $.
  $d x Y $.
  $d x R $.
  $d x F $.
  $d x G $.
  $d x W $.
  $d x B $.
  $d t X $.
  $d t Y $.
  $d t R $.
  $d t F $.
  $d t G $.
  $d t W $.
  $d t B $.
  $d x ph $.
  rmexlin4.1 $e |- ( ph -> B e. CC ) $.
  rmexlin4.2 $e |- ( ph -> ( t e. ( X [,] ( X + R ) ) |-> ( F ` ( t + ( _i x.
    Y ) ) ) ) e. L^1 ) $.
  rmexlin4.3 $e |- ( ph -> ( t e. ( X [,] ( X + R ) ) |-> ( F ` ( t + ( _i x.
    ( Y + R ) ) ) ) ) e. L^1 ) $.
  rmexlin4.4 $e |- ( ph -> ( t e. ( Y [,] ( Y + R ) ) |-> ( F ` ( ( X + R ) +
    ( _i x. t ) ) ) ) e. L^1 ) $.
  rmexlin4.5 $e |- ( ph -> ( t e. ( Y [,] ( Y + R ) ) |-> ( F ` ( X + ( _i x.
    t ) ) ) ) e. L^1 ) $.
  rmexlin4.6 $e |- ( ph -> ( t e. ( X [,] ( X + R ) ) |-> ( G ` ( t + ( _i x.
    Y ) ) ) ) e. L^1 ) $.
  rmexlin4.7 $e |- ( ph -> ( t e. ( X [,] ( X + R ) ) |-> ( G ` ( t + ( _i x.
    ( Y + R ) ) ) ) ) e. L^1 ) $.
  rmexlin4.8 $e |- ( ph -> ( t e. ( Y [,] ( Y + R ) ) |-> ( G ` ( ( X + R ) +
    ( _i x. t ) ) ) ) e. L^1 ) $.
  rmexlin4.9 $e |- ( ph -> ( t e. ( Y [,] ( Y + R ) ) |-> ( G ` ( X + ( _i x.
    t ) ) ) ) e. L^1 ) $.
  rmexlin4.10 $e |- ( ph -> A. t e. ( X [,] ( X + R ) ) ( W ` ( t + ( _i x. Y
    ) ) ) = ( ( F ` ( t + ( _i x. Y ) ) ) - ( B x. ( G ` ( t + ( _i x. Y ) ) )
    ) ) ) $.
  rmexlin4.11 $e |- ( ph -> A. t e. ( X [,] ( X + R ) ) ( W ` ( t + ( _i x. (
    Y + R ) ) ) ) = ( ( F ` ( t + ( _i x. ( Y + R ) ) ) ) - ( B x. ( G ` ( t +
    ( _i x. ( Y + R ) ) ) ) ) ) ) $.
  rmexlin4.12 $e |- ( ph -> A. t e. ( Y [,] ( Y + R ) ) ( W ` ( ( X + R ) + (
    _i x. t ) ) ) = ( ( F ` ( ( X + R ) + ( _i x. t ) ) ) - ( B x. ( G ` ( ( X
    + R ) + ( _i x. t ) ) ) ) ) ) $.
  rmexlin4.13 $e |- ( ph -> A. t e. ( Y [,] ( Y + R ) ) ( W ` ( X + ( _i x. t
    ) ) ) = ( ( F ` ( X + ( _i x. t ) ) ) - ( B x. ( G ` ( X + ( _i x. t ) ) )
    ) ) ) $.
  $( Linearity on the four sides. Singularities in the interior do not affect
    this formula. $)
  rmexlin4 $p |- ( ph -> ( ( S. ( X [,] ( X + R ) ) ( W ` ( t + ( _i x. Y ) )
    ) _d t - S. ( X [,] ( X + R ) ) ( W ` ( t + ( _i x. ( Y + R ) ) ) ) _d t )
    + ( _i x. ( S. ( Y [,] ( Y + R ) ) ( W ` ( ( X + R ) + ( _i x. t ) ) ) _d
    t - S. ( Y [,] ( Y + R ) ) ( W ` ( X + ( _i x. t ) ) ) _d t ) ) ) = ( ( (
    S. ( X [,] ( X + R ) ) ( F ` ( t + ( _i x. Y ) ) ) _d t - S. ( X [,] ( X +
    R ) ) ( F ` ( t + ( _i x. ( Y + R ) ) ) ) _d t ) + ( _i x. ( S. ( Y [,] (
    Y + R ) ) ( F ` ( ( X + R ) + ( _i x. t ) ) ) _d t - S. ( Y [,] ( Y + R )
    ) ( F ` ( X + ( _i x. t ) ) ) _d t ) ) ) - ( B x. ( ( S. ( X [,] ( X + R )
    ) ( G ` ( t + ( _i x. Y ) ) ) _d t - S. ( X [,] ( X + R ) ) ( G ` ( t + (
    _i x. ( Y + R ) ) ) ) _d t ) + ( _i x. ( S. ( Y [,] ( Y + R ) ) ( G ` ( (
    X + R ) + ( _i x. t ) ) ) _d t - S. ( Y [,] ( Y + R ) ) ( G ` ( X + ( _i
    x. t ) ) ) _d t ) ) ) ) ) ) $=
    wph vt cX cX cR caddc co cicc co vt cv ci cY cmul co caddc co cW cfv citg
      vt cX cX cR caddc co cicc co vt cv ci cY cR caddc co cmul co caddc co cW
      cfv citg cmin co ci vt cY cY cR caddc co cicc co cX cR caddc co ci vt cv
      cmul co caddc co cW cfv citg vt cY cY cR caddc co cicc co cX ci vt cv
      cmul co caddc co cW cfv citg cmin co cmul co caddc co vt cX cX cR caddc
      co cicc co vt cv ci cY cmul co caddc co cF cfv citg cB vt cX cX cR caddc
      co cicc co vt cv ci cY cmul co caddc co cG cfv citg cmul co cmin co vt
      cX cX cR caddc co cicc co vt cv ci cY cR caddc co cmul co caddc co cF
      cfv citg cB vt cX cX cR caddc co cicc co vt cv ci cY cR caddc co cmul co
      caddc co cG cfv citg cmul co cmin co cmin co ci vt cY cY cR caddc co
      cicc co cX cR caddc co ci vt cv cmul co caddc co cF cfv citg cB vt cY cY
      cR caddc co cicc co cX cR caddc co ci vt cv cmul co caddc co cG cfv citg
      cmul co cmin co vt cY cY cR caddc co cicc co cX ci vt cv cmul co caddc
      co cF cfv citg cB vt cY cY cR caddc co cicc co cX ci vt cv cmul co caddc
      co cG cfv citg cmul co cmin co cmin co cmul co caddc co vt cX cX cR
      caddc co cicc co vt cv ci cY cmul co caddc co cF cfv citg vt cX cX cR
      caddc co cicc co vt cv ci cY cR caddc co cmul co caddc co cF cfv citg
      cmin co ci vt cY cY cR caddc co cicc co cX cR caddc co ci vt cv cmul co
      caddc co cF cfv citg vt cY cY cR caddc co cicc co cX ci vt cv cmul co
      caddc co cF cfv citg cmin co cmul co caddc co cB vt cX cX cR caddc co
      cicc co vt cv ci cY cmul co caddc co cG cfv citg vt cX cX cR caddc co
      cicc co vt cv ci cY cR caddc co cmul co caddc co cG cfv citg cmin co ci
      vt cY cY cR caddc co cicc co cX cR caddc co ci vt cv cmul co caddc co cG
      cfv citg vt cY cY cR caddc co cicc co cX ci vt cv cmul co caddc co cG
      cfv citg cmin co cmul co caddc co cmul co cmin co wph vt cX cX cR caddc
      co cicc co vt cv ci cY cmul co caddc co cW cfv citg vt cX cX cR caddc co
      cicc co vt cv ci cY cR caddc co cmul co caddc co cW cfv citg cmin co vt
      cX cX cR caddc co cicc co vt cv ci cY cmul co caddc co cF cfv citg cB vt
      cX cX cR caddc co cicc co vt cv ci cY cmul co caddc co cG cfv citg cmul
      co cmin co vt cX cX cR caddc co cicc co vt cv ci cY cR caddc co cmul co
      caddc co cF cfv citg cB vt cX cX cR caddc co cicc co vt cv ci cY cR
      caddc co cmul co caddc co cG cfv citg cmul co cmin co cmin co ci vt cY
      cY cR caddc co cicc co cX cR caddc co ci vt cv cmul co caddc co cW cfv
      citg vt cY cY cR caddc co cicc co cX ci vt cv cmul co caddc co cW cfv
      citg cmin co cmul co ci vt cY cY cR caddc co cicc co cX cR caddc co ci
      vt cv cmul co caddc co cF cfv citg cB vt cY cY cR caddc co cicc co cX cR
      caddc co ci vt cv cmul co caddc co cG cfv citg cmul co cmin co vt cY cY
      cR caddc co cicc co cX ci vt cv cmul co caddc co cF cfv citg cB vt cY cY
      cR caddc co cicc co cX ci vt cv cmul co caddc co cG cfv citg cmul co
      cmin co cmin co cmul co caddc wph vt cX cX cR caddc co cicc co vt cv ci
      cY cmul co caddc co cW cfv citg vt cX cX cR caddc co cicc co vt cv ci cY
      cmul co caddc co cF cfv citg cB vt cX cX cR caddc co cicc co vt cv ci cY
      cmul co caddc co cG cfv citg cmul co cmin co vt cX cX cR caddc co cicc
      co vt cv ci cY cR caddc co cmul co caddc co cW cfv citg vt cX cX cR
      caddc co cicc co vt cv ci cY cR caddc co cmul co caddc co cF cfv citg cB
      vt cX cX cR caddc co cicc co vt cv ci cY cR caddc co cmul co caddc co cG
      cfv citg cmul co cmin co cmin wph vx vt cB cX cX cR caddc co cicc co vt
      cv ci cY cmul co caddc co cF cG vx cv ci cY cmul co caddc co cW vt cv vx
      cv ci cY cmul co caddc oveq1 rmexlin4.1 rmexlin4.2 rmexlin4.6
      rmexlin4.10 rmexipathlin wph vx vt cB cX cX cR caddc co cicc co vt cv ci
      cY cR caddc co cmul co caddc co cF cG vx cv ci cY cR caddc co cmul co
      caddc co cW vt cv vx cv ci cY cR caddc co cmul co caddc oveq1 rmexlin4.1
      rmexlin4.3 rmexlin4.7 rmexlin4.11 rmexipathlin oveq12d wph vt cY cY cR
      caddc co cicc co cX cR caddc co ci vt cv cmul co caddc co cW cfv citg vt
      cY cY cR caddc co cicc co cX ci vt cv cmul co caddc co cW cfv citg cmin
      co vt cY cY cR caddc co cicc co cX cR caddc co ci vt cv cmul co caddc co
      cF cfv citg cB vt cY cY cR caddc co cicc co cX cR caddc co ci vt cv cmul
      co caddc co cG cfv citg cmul co cmin co vt cY cY cR caddc co cicc co cX
      ci vt cv cmul co caddc co cF cfv citg cB vt cY cY cR caddc co cicc co cX
      ci vt cv cmul co caddc co cG cfv citg cmul co cmin co cmin co ci cmul
      wph vt cY cY cR caddc co cicc co cX cR caddc co ci vt cv cmul co caddc
      co cW cfv citg vt cY cY cR caddc co cicc co cX cR caddc co ci vt cv cmul
      co caddc co cF cfv citg cB vt cY cY cR caddc co cicc co cX cR caddc co
      ci vt cv cmul co caddc co cG cfv citg cmul co cmin co vt cY cY cR caddc
      co cicc co cX ci vt cv cmul co caddc co cW cfv citg vt cY cY cR caddc co
      cicc co cX ci vt cv cmul co caddc co cF cfv citg cB vt cY cY cR caddc co
      cicc co cX ci vt cv cmul co caddc co cG cfv citg cmul co cmin co cmin
      wph vx vt cB cY cY cR caddc co cicc co cX cR caddc co ci vt cv cmul co
      caddc co cF cG cX cR caddc co ci vx cv cmul co caddc co cW vt cv vx cv
      wceq ci vt cv cmul co ci vx cv cmul co cX cR caddc co caddc vt cv vx cv
      ci cmul oveq2 oveq2d rmexlin4.1 rmexlin4.4 rmexlin4.8 rmexlin4.12
      rmexipathlin wph vx vt cB cY cY cR caddc co cicc co cX ci vt cv cmul co
      caddc co cF cG cX ci vx cv cmul co caddc co cW vt cv vx cv wceq ci vt cv
      cmul co ci vx cv cmul co cX caddc vt cv vx cv ci cmul oveq2 oveq2d
      rmexlin4.1 rmexlin4.5 rmexlin4.9 rmexlin4.13 rmexipathlin oveq12d oveq2d
      oveq12d wph vt cX cX cR caddc co cicc co vt cv ci cY cmul co caddc co cF
      cfv citg vt cX cX cR caddc co cicc co vt cv ci cY cR caddc co cmul co
      caddc co cF cfv citg vt cY cY cR caddc co cicc co cX cR caddc co ci vt
      cv cmul co caddc co cF cfv citg vt cY cY cR caddc co cicc co cX ci vt cv
      cmul co caddc co cF cfv citg cB vt cX cX cR caddc co cicc co vt cv ci cY
      cmul co caddc co cG cfv citg vt cX cX cR caddc co cicc co vt cv ci cY cR
      caddc co cmul co caddc co cG cfv citg vt cY cY cR caddc co cicc co cX cR
      caddc co ci vt cv cmul co caddc co cG cfv citg vt cY cY cR caddc co cicc
      co cX ci vt cv cmul co caddc co cG cfv citg wph vx vt cB cX cX cR caddc
      co cicc co vt cv ci cY cmul co caddc co cF cG vx cv ci cY cmul co caddc
      co vt cv vx cv ci cY cmul co caddc oveq1 rmexlin4.1 rmexlin4.2
      rmexlin4.6 rmexipathlc wph vx vt cB cX cX cR caddc co cicc co vt cv ci
      cY cR caddc co cmul co caddc co cF cG vx cv ci cY cR caddc co cmul co
      caddc co vt cv vx cv ci cY cR caddc co cmul co caddc oveq1 rmexlin4.1
      rmexlin4.3 rmexlin4.7 rmexipathlc wph vx vt cB cY cY cR caddc co cicc co
      cX cR caddc co ci vt cv cmul co caddc co cF cG cX cR caddc co ci vx cv
      cmul co caddc co vt cv vx cv wceq ci vt cv cmul co ci vx cv cmul co cX
      cR caddc co caddc vt cv vx cv ci cmul oveq2 oveq2d rmexlin4.1 rmexlin4.4
      rmexlin4.8 rmexipathlc wph vx vt cB cY cY cR caddc co cicc co cX ci vt
      cv cmul co caddc co cF cG cX ci vx cv cmul co caddc co vt cv vx cv wceq
      ci vt cv cmul co ci vx cv cmul co cX caddc vt cv vx cv ci cmul oveq2
      oveq2d rmexlin4.1 rmexlin4.5 rmexlin4.9 rmexipathlc wph vx vt cB cX cX
      cR caddc co cicc co vt cv ci cY cmul co caddc co cF cG vx cv ci cY cmul
      co caddc co vt cv vx cv ci cY cmul co caddc oveq1 rmexlin4.1 rmexlin4.2
      rmexlin4.6 rmexipathrc wph vx vt cB cX cX cR caddc co cicc co vt cv ci
      cY cR caddc co cmul co caddc co cF cG vx cv ci cY cR caddc co cmul co
      caddc co vt cv vx cv ci cY cR caddc co cmul co caddc oveq1 rmexlin4.1
      rmexlin4.3 rmexlin4.7 rmexipathrc wph vx vt cB cY cY cR caddc co cicc co
      cX cR caddc co ci vt cv cmul co caddc co cF cG cX cR caddc co ci vx cv
      cmul co caddc co vt cv vx cv wceq ci vt cv cmul co ci vx cv cmul co cX
      cR caddc co caddc vt cv vx cv ci cmul oveq2 oveq2d rmexlin4.1 rmexlin4.4
      rmexlin4.8 rmexipathrc wph vx vt cB cY cY cR caddc co cicc co cX ci vt
      cv cmul co caddc co cF cG cX ci vx cv cmul co caddc co vt cv vx cv wceq
      ci vt cv cmul co ci vx cv cmul co cX caddc vt cv vx cv ci cmul oveq2
      oveq2d rmexlin4.1 rmexlin4.5 rmexlin4.9 rmexipathrc rmexlin4.1
      rmexorientl eqtrd $.
$}

${
  $d t X $.
  $d t Y $.
  $d t R $.
  $d t F $.
  $d t G $.
  $d t W $.
  $d t A $.
  $d t B $.
  rmexlside.1 $e |- ( ph -> X e. RR ) $.
  rmexlside.2 $e |- ( ph -> Y e. RR ) $.
  rmexlside.3 $e |- ( ph -> R e. RR+ ) $.
  rmexlside.4 $e |- ( ph -> F e. ( A -cn-> CC ) ) $.
  rmexlside.5 $e |- ( ph -> A. t e. ( X [,] ( X + R ) ) ( t + ( _i x. Y ) ) e.
    A ) $.
  rmexlside.6 $e |- ( ph -> A. t e. ( X [,] ( X + R ) ) ( t + ( _i x. ( Y + R
    ) ) ) e. A ) $.
  rmexlside.7 $e |- ( ph -> A. t e. ( Y [,] ( Y + R ) ) ( ( X + R ) + ( _i x.
    t ) ) e. A ) $.
  rmexlside.8 $e |- ( ph -> A. t e. ( Y [,] ( Y + R ) ) ( X + ( _i x. t ) ) e.
    A ) $.
  rmexlside.9 $e |- ( ph -> G e. ( A -cn-> CC ) ) $.
  rmexlside.10 $e |- ( ph -> B e. CC ) $.
  rmexlside.11 $e |- ( ph -> A. t e. ( X [,] ( X + R ) ) ( W ` ( t + ( _i x. Y
    ) ) ) = ( ( F ` ( t + ( _i x. Y ) ) ) - ( B x. ( G ` ( t + ( _i x. Y ) ) )
    ) ) ) $.
  rmexlside.12 $e |- ( ph -> A. t e. ( X [,] ( X + R ) ) ( W ` ( t + ( _i x. (
    Y + R ) ) ) ) = ( ( F ` ( t + ( _i x. ( Y + R ) ) ) ) - ( B x. ( G ` ( t +
    ( _i x. ( Y + R ) ) ) ) ) ) ) $.
  rmexlside.13 $e |- ( ph -> A. t e. ( Y [,] ( Y + R ) ) ( W ` ( ( X + R ) + (
    _i x. t ) ) ) = ( ( F ` ( ( X + R ) + ( _i x. t ) ) ) - ( B x. ( G ` ( ( X
    + R ) + ( _i x. t ) ) ) ) ) ) $.
  rmexlside.14 $e |- ( ph -> A. t e. ( Y [,] ( Y + R ) ) ( W ` ( X + ( _i x. t
    ) ) ) = ( ( F ` ( X + ( _i x. t ) ) ) - ( B x. ( G ` ( X + ( _i x. t ) ) )
    ) ) ) $.
  $( Two continuous functions obey the scaled difference identity along a
    square whenever their domain contains the sides. $)
  rmexlside $p |- ( ph -> ( ( S. ( X [,] ( X + R ) ) ( W ` ( t + ( _i x. Y ) )
    ) _d t - S. ( X [,] ( X + R ) ) ( W ` ( t + ( _i x. ( Y + R ) ) ) ) _d t )
    + ( _i x. ( S. ( Y [,] ( Y + R ) ) ( W ` ( ( X + R ) + ( _i x. t ) ) ) _d
    t - S. ( Y [,] ( Y + R ) ) ( W ` ( X + ( _i x. t ) ) ) _d t ) ) ) = ( ( (
    S. ( X [,] ( X + R ) ) ( F ` ( t + ( _i x. Y ) ) ) _d t - S. ( X [,] ( X +
    R ) ) ( F ` ( t + ( _i x. ( Y + R ) ) ) ) _d t ) + ( _i x. ( S. ( Y [,] (
    Y + R ) ) ( F ` ( ( X + R ) + ( _i x. t ) ) ) _d t - S. ( Y [,] ( Y + R )
    ) ( F ` ( X + ( _i x. t ) ) ) _d t ) ) ) - ( B x. ( ( S. ( X [,] ( X + R )
    ) ( G ` ( t + ( _i x. Y ) ) ) _d t - S. ( X [,] ( X + R ) ) ( G ` ( t + (
    _i x. ( Y + R ) ) ) ) _d t ) + ( _i x. ( S. ( Y [,] ( Y + R ) ) ( G ` ( (
    X + R ) + ( _i x. t ) ) ) _d t - S. ( Y [,] ( Y + R ) ) ( G ` ( X + ( _i
    x. t ) ) ) _d t ) ) ) ) ) ) $=
    wph vt cB cR cF cG cW cX cY rmexlside.10 wph vt cA cR cF cX cY rmexlside.1
      rmexlside.2 rmexlside.3 rmexlside.4 rmexlside.5 rmexpathh wph vt cA cR
      cF cX cY cR caddc co rmexlside.1 wph cY cR rmexlside.2 wph cR
      rmexlside.3 rpred readdcld rmexlside.3 rmexlside.4 rmexlside.6 rmexpathh
      wph vt cA cR cF cX cR caddc co cY wph cX cR rmexlside.1 wph cR
      rmexlside.3 rpred readdcld rmexlside.2 rmexlside.3 rmexlside.4
      rmexlside.7 rmexpathv wph vt cA cR cF cX cY rmexlside.1 rmexlside.2
      rmexlside.3 rmexlside.4 rmexlside.8 rmexpathv wph vt cA cR cG cX cY
      rmexlside.1 rmexlside.2 rmexlside.3 rmexlside.9 rmexlside.5 rmexpathh
      wph vt cA cR cG cX cY cR caddc co rmexlside.1 wph cY cR rmexlside.2 wph
      cR rmexlside.3 rpred readdcld rmexlside.3 rmexlside.9 rmexlside.6
      rmexpathh wph vt cA cR cG cX cR caddc co cY wph cX cR rmexlside.1 wph cR
      rmexlside.3 rpred readdcld rmexlside.2 rmexlside.3 rmexlside.9
      rmexlside.7 rmexpathv wph vt cA cR cG cX cY rmexlside.1 rmexlside.2
      rmexlside.3 rmexlside.9 rmexlside.8 rmexpathv rmexlside.11 rmexlside.12
      rmexlside.13 rmexlside.14 rmexlin4 $.
$}

${
  $d t z j x $.
  $d t X $.
  $d t Y $.
  $d t R $.
  $d t F $.
  $d t A $.
  $d t M $.
  $d j X $.
  $d j Y $.
  $d j R $.
  $d j F $.
  $d j A $.
  $d j M $.
  $d x X $.
  $d x Y $.
  $d x R $.
  $d x F $.
  $d x A $.
  $d x M $.
  $d z X $.
  $d z Y $.
  $d z R $.
  $d x ph $.
  $d j ph $.
  rmexcbound.1 $e |- ( ph -> X e. RR ) $.
  rmexcbound.2 $e |- ( ph -> Y e. RR ) $.
  rmexcbound.3 $e |- ( ph -> R e. RR+ ) $.
  rmexcbound.4 $e |- ( ph -> F e. ( A -cn-> CC ) ) $.
  rmexcbound.5 $e |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( X [,] ( X + R ) )
    /\ ( Im ` z ) e. ( Y [,] ( Y + R ) ) ) } C_ A ) $.
  rmexcbound.6 $e |- ( ph -> M e. RR ) $.
  rmexcbound.b $e |- ( ( ph /\ j e. { z e. CC | ( ( Re ` z ) e. ( X [,] ( X +
    R ) ) /\ ( Im ` z ) e. ( Y [,] ( Y + R ) ) ) } ) -> ( abs ` ( F ` j ) ) <_
    M ) $.
  $( The perimeter bound specialized to an estimate on the entire closed
    square. $)
  rmexcbound $p |- ( ph -> ( abs ` ( ( S. ( X [,] ( X + R ) ) ( F ` ( t + ( _i
    x. Y ) ) ) _d t - S. ( X [,] ( X + R ) ) ( F ` ( t + ( _i x. ( Y + R ) ) )
    ) _d t ) + ( _i x. ( S. ( Y [,] ( Y + R ) ) ( F ` ( ( X + R ) + ( _i x. t
    ) ) ) _d t - S. ( Y [,] ( Y + R ) ) ( F ` ( X + ( _i x. t ) ) ) _d t ) ) )
    ) <_ ( ( 4 x. R ) x. M ) ) $=
    wph vt cA cR cF cM cX cY rmexcbound.1 rmexcbound.2 rmexcbound.3
      rmexcbound.4 wph vz vt cA cR cX cY rmexcbound.1 rmexcbound.2
      rmexcbound.3 rmexcbound.5 rmexside1 wph vz vt cA cR cX cY rmexcbound.1
      rmexcbound.2 rmexcbound.3 rmexcbound.5 rmexside2 wph vz vt cA cR cX cY
      rmexcbound.1 rmexcbound.2 rmexcbound.3 rmexcbound.5 rmexside3 wph vz vt
      cA cR cX cY rmexcbound.1 rmexcbound.2 rmexcbound.3 rmexcbound.5
      rmexside4 rmexcbound.6 wph vx cv ci cY cmul co caddc co cF cfv cabs cfv
      cM cle wbr vx cX cX cR caddc co cicc co wral vt cv ci cY cmul co caddc
      co cF cfv cabs cfv cM cle wbr vt cX cX cR caddc co cicc co wral wph vx
      cv ci cY cmul co caddc co cF cfv cabs cfv cM cle wbr vx cX cX cR caddc
      co cicc co wph vx cv cX cX cR caddc co cicc co wcel wa vj cv cF cfv cabs
      cfv cM cle wbr vx cv ci cY cmul co caddc co cF cfv cabs cfv cM cle wbr
      vj vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR
      caddc co cicc co wcel wa vz cc crab vx cv ci cY cmul co caddc co vj cv
      vx cv ci cY cmul co caddc co wceq vj cv cF cfv cabs cfv vx cv ci cY cmul
      co caddc co cF cfv cabs cfv cM cle vj cv vx cv ci cY cmul co caddc co
      wceq vj cv cF cfv vx cv ci cY cmul co caddc co cF cfv cabs vj cv vx cv
      ci cY cmul co caddc co wceq vj cv vx cv ci cY cmul co caddc co cF vj cv
      vx cv ci cY cmul co caddc co wceq id fveq2d fveq2d breq1d wph vj cv cF
      cfv cabs cfv cM cle wbr vj vz cv cre cfv cX cX cR caddc co cicc co wcel
      vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab wral vx cv cX
      cX cR caddc co cicc co wcel wph vj cv cF cfv cabs cfv cM cle wbr vj vz
      cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc
      co cicc co wcel wa vz cc crab rmexcbound.b ralrimiva adantr wph vx cv ci
      cY cmul co caddc co vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv
      cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab wcel vx cX cX cR
      caddc co cicc co wph vt cv ci cY cmul co caddc co vz cv cre cfv cX cX cR
      caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz
      cc crab wcel vt cX cX cR caddc co cicc co wral vx cv ci cY cmul co caddc
      co vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR
      caddc co cicc co wcel wa vz cc crab wcel vx cX cX cR caddc co cicc co
      wral wph vz vt cR cX cY rmexcbound.1 rmexcbound.2 rmexcbound.3
      rmexqedge1 vt cv ci cY cmul co caddc co vz cv cre cfv cX cX cR caddc co
      cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab
      wcel vx cv ci cY cmul co caddc co vz cv cre cfv cX cX cR caddc co cicc
      co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab wcel
      vt vx cX cX cR caddc co cicc co vt cv vx cv wceq vt cv ci cY cmul co
      caddc co vx cv ci cY cmul co caddc co wceq vt cv ci cY cmul co caddc co
      vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR
      caddc co cicc co wcel wa vz cc crab wcel vx cv ci cY cmul co caddc co vz
      cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc
      co cicc co wcel wa vz cc crab wcel wb vt cv vx cv ci cY cmul co caddc
      oveq1 vt cv ci cY cmul co caddc co vx cv ci cY cmul co caddc co vz cv
      cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co
      cicc co wcel wa vz cc crab eleq1 syl cbvralv sylib r19.21bi rspcdva
      ralrimiva vt cv ci cY cmul co caddc co cF cfv cabs cfv cM cle wbr vx cv
      ci cY cmul co caddc co cF cfv cabs cfv cM cle wbr vt vx cX cX cR caddc
      co cicc co vt cv vx cv wceq vt cv ci cY cmul co caddc co cF cfv cabs cfv
      vx cv ci cY cmul co caddc co cF cfv cabs cfv cM cle vt cv vx cv wceq vt
      cv ci cY cmul co caddc co cF cfv vx cv ci cY cmul co caddc co cF cfv
      cabs vt cv vx cv wceq vt cv ci cY cmul co caddc co vx cv ci cY cmul co
      caddc co cF vt cv vx cv ci cY cmul co caddc oveq1 fveq2d fveq2d breq1d
      cbvralv sylibr wph vx cv ci cY cR caddc co cmul co caddc co cF cfv cabs
      cfv cM cle wbr vx cX cX cR caddc co cicc co wral vt cv ci cY cR caddc co
      cmul co caddc co cF cfv cabs cfv cM cle wbr vt cX cX cR caddc co cicc co
      wral wph vx cv ci cY cR caddc co cmul co caddc co cF cfv cabs cfv cM cle
      wbr vx cX cX cR caddc co cicc co wph vx cv cX cX cR caddc co cicc co
      wcel wa vj cv cF cfv cabs cfv cM cle wbr vx cv ci cY cR caddc co cmul co
      caddc co cF cfv cabs cfv cM cle wbr vj vz cv cre cfv cX cX cR caddc co
      cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab
      vx cv ci cY cR caddc co cmul co caddc co vj cv vx cv ci cY cR caddc co
      cmul co caddc co wceq vj cv cF cfv cabs cfv vx cv ci cY cR caddc co cmul
      co caddc co cF cfv cabs cfv cM cle vj cv vx cv ci cY cR caddc co cmul co
      caddc co wceq vj cv cF cfv vx cv ci cY cR caddc co cmul co caddc co cF
      cfv cabs vj cv vx cv ci cY cR caddc co cmul co caddc co wceq vj cv vx cv
      ci cY cR caddc co cmul co caddc co cF vj cv vx cv ci cY cR caddc co cmul
      co caddc co wceq id fveq2d fveq2d breq1d wph vj cv cF cfv cabs cfv cM
      cle wbr vj vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY
      cY cR caddc co cicc co wcel wa vz cc crab wral vx cv cX cX cR caddc co
      cicc co wcel wph vj cv cF cfv cabs cfv cM cle wbr vj vz cv cre cfv cX cX
      cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa
      vz cc crab rmexcbound.b ralrimiva adantr wph vx cv ci cY cR caddc co
      cmul co caddc co vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim
      cfv cY cY cR caddc co cicc co wcel wa vz cc crab wcel vx cX cX cR caddc
      co cicc co wph vt cv ci cY cR caddc co cmul co caddc co vz cv cre cfv cX
      cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel
      wa vz cc crab wcel vt cX cX cR caddc co cicc co wral vx cv ci cY cR
      caddc co cmul co caddc co vz cv cre cfv cX cX cR caddc co cicc co wcel
      vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab wcel vx cX cX
      cR caddc co cicc co wral wph vz vt cR cX cY rmexcbound.1 rmexcbound.2
      rmexcbound.3 rmexqedge2 vt cv ci cY cR caddc co cmul co caddc co vz cv
      cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co
      cicc co wcel wa vz cc crab wcel vx cv ci cY cR caddc co cmul co caddc co
      vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR
      caddc co cicc co wcel wa vz cc crab wcel vt vx cX cX cR caddc co cicc co
      vt cv vx cv wceq vt cv ci cY cR caddc co cmul co caddc co vx cv ci cY cR
      caddc co cmul co caddc co wceq vt cv ci cY cR caddc co cmul co caddc co
      vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR
      caddc co cicc co wcel wa vz cc crab wcel vx cv ci cY cR caddc co cmul co
      caddc co vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY
      cY cR caddc co cicc co wcel wa vz cc crab wcel wb vt cv vx cv ci cY cR
      caddc co cmul co caddc oveq1 vt cv ci cY cR caddc co cmul co caddc co vx
      cv ci cY cR caddc co cmul co caddc co vz cv cre cfv cX cX cR caddc co
      cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab
      eleq1 syl cbvralv sylib r19.21bi rspcdva ralrimiva vt cv ci cY cR caddc
      co cmul co caddc co cF cfv cabs cfv cM cle wbr vx cv ci cY cR caddc co
      cmul co caddc co cF cfv cabs cfv cM cle wbr vt vx cX cX cR caddc co cicc
      co vt cv vx cv wceq vt cv ci cY cR caddc co cmul co caddc co cF cfv cabs
      cfv vx cv ci cY cR caddc co cmul co caddc co cF cfv cabs cfv cM cle vt
      cv vx cv wceq vt cv ci cY cR caddc co cmul co caddc co cF cfv vx cv ci
      cY cR caddc co cmul co caddc co cF cfv cabs vt cv vx cv wceq vt cv ci cY
      cR caddc co cmul co caddc co vx cv ci cY cR caddc co cmul co caddc co cF
      vt cv vx cv ci cY cR caddc co cmul co caddc oveq1 fveq2d fveq2d breq1d
      cbvralv sylibr wph cX cR caddc co ci vx cv cmul co caddc co cF cfv cabs
      cfv cM cle wbr vx cY cY cR caddc co cicc co wral cX cR caddc co ci vt cv
      cmul co caddc co cF cfv cabs cfv cM cle wbr vt cY cY cR caddc co cicc co
      wral wph cX cR caddc co ci vx cv cmul co caddc co cF cfv cabs cfv cM cle
      wbr vx cY cY cR caddc co cicc co wph vx cv cY cY cR caddc co cicc co
      wcel wa vj cv cF cfv cabs cfv cM cle wbr cX cR caddc co ci vx cv cmul co
      caddc co cF cfv cabs cfv cM cle wbr vj vz cv cre cfv cX cX cR caddc co
      cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab
      cX cR caddc co ci vx cv cmul co caddc co vj cv cX cR caddc co ci vx cv
      cmul co caddc co wceq vj cv cF cfv cabs cfv cX cR caddc co ci vx cv cmul
      co caddc co cF cfv cabs cfv cM cle vj cv cX cR caddc co ci vx cv cmul co
      caddc co wceq vj cv cF cfv cX cR caddc co ci vx cv cmul co caddc co cF
      cfv cabs vj cv cX cR caddc co ci vx cv cmul co caddc co wceq vj cv cX cR
      caddc co ci vx cv cmul co caddc co cF vj cv cX cR caddc co ci vx cv cmul
      co caddc co wceq id fveq2d fveq2d breq1d wph vj cv cF cfv cabs cfv cM
      cle wbr vj vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY
      cY cR caddc co cicc co wcel wa vz cc crab wral vx cv cY cY cR caddc co
      cicc co wcel wph vj cv cF cfv cabs cfv cM cle wbr vj vz cv cre cfv cX cX
      cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa
      vz cc crab rmexcbound.b ralrimiva adantr wph cX cR caddc co ci vx cv
      cmul co caddc co vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim
      cfv cY cY cR caddc co cicc co wcel wa vz cc crab wcel vx cY cY cR caddc
      co cicc co wph cX cR caddc co ci vt cv cmul co caddc co vz cv cre cfv cX
      cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel
      wa vz cc crab wcel vt cY cY cR caddc co cicc co wral cX cR caddc co ci
      vx cv cmul co caddc co vz cv cre cfv cX cX cR caddc co cicc co wcel vz
      cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab wcel vx cY cY cR
      caddc co cicc co wral wph vz vt cR cX cY rmexcbound.1 rmexcbound.2
      rmexcbound.3 rmexqedge3 cX cR caddc co ci vt cv cmul co caddc co vz cv
      cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co
      cicc co wcel wa vz cc crab wcel cX cR caddc co ci vx cv cmul co caddc co
      vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR
      caddc co cicc co wcel wa vz cc crab wcel vt vx cY cY cR caddc co cicc co
      vt cv vx cv wceq cX cR caddc co ci vt cv cmul co caddc co cX cR caddc co
      ci vx cv cmul co caddc co wceq cX cR caddc co ci vt cv cmul co caddc co
      vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR
      caddc co cicc co wcel wa vz cc crab wcel cX cR caddc co ci vx cv cmul co
      caddc co vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY
      cY cR caddc co cicc co wcel wa vz cc crab wcel wb vt cv vx cv wceq ci vt
      cv cmul co ci vx cv cmul co cX cR caddc co caddc vt cv vx cv ci cmul
      oveq2 oveq2d cX cR caddc co ci vt cv cmul co caddc co cX cR caddc co ci
      vx cv cmul co caddc co vz cv cre cfv cX cX cR caddc co cicc co wcel vz
      cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab eleq1 syl
      cbvralv sylib r19.21bi rspcdva ralrimiva cX cR caddc co ci vt cv cmul co
      caddc co cF cfv cabs cfv cM cle wbr cX cR caddc co ci vx cv cmul co
      caddc co cF cfv cabs cfv cM cle wbr vt vx cY cY cR caddc co cicc co vt
      cv vx cv wceq cX cR caddc co ci vt cv cmul co caddc co cF cfv cabs cfv
      cX cR caddc co ci vx cv cmul co caddc co cF cfv cabs cfv cM cle vt cv vx
      cv wceq cX cR caddc co ci vt cv cmul co caddc co cF cfv cX cR caddc co
      ci vx cv cmul co caddc co cF cfv cabs vt cv vx cv wceq cX cR caddc co ci
      vt cv cmul co caddc co cX cR caddc co ci vx cv cmul co caddc co cF vt cv
      vx cv wceq ci vt cv cmul co ci vx cv cmul co cX cR caddc co caddc vt cv
      vx cv ci cmul oveq2 oveq2d fveq2d fveq2d breq1d cbvralv sylibr wph cX ci
      vx cv cmul co caddc co cF cfv cabs cfv cM cle wbr vx cY cY cR caddc co
      cicc co wral cX ci vt cv cmul co caddc co cF cfv cabs cfv cM cle wbr vt
      cY cY cR caddc co cicc co wral wph cX ci vx cv cmul co caddc co cF cfv
      cabs cfv cM cle wbr vx cY cY cR caddc co cicc co wph vx cv cY cY cR
      caddc co cicc co wcel wa vj cv cF cfv cabs cfv cM cle wbr cX ci vx cv
      cmul co caddc co cF cfv cabs cfv cM cle wbr vj vz cv cre cfv cX cX cR
      caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz
      cc crab cX ci vx cv cmul co caddc co vj cv cX ci vx cv cmul co caddc co
      wceq vj cv cF cfv cabs cfv cX ci vx cv cmul co caddc co cF cfv cabs cfv
      cM cle vj cv cX ci vx cv cmul co caddc co wceq vj cv cF cfv cX ci vx cv
      cmul co caddc co cF cfv cabs vj cv cX ci vx cv cmul co caddc co wceq vj
      cv cX ci vx cv cmul co caddc co cF vj cv cX ci vx cv cmul co caddc co
      wceq id fveq2d fveq2d breq1d wph vj cv cF cfv cabs cfv cM cle wbr vj vz
      cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc
      co cicc co wcel wa vz cc crab wral vx cv cY cY cR caddc co cicc co wcel
      wph vj cv cF cfv cabs cfv cM cle wbr vj vz cv cre cfv cX cX cR caddc co
      cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab
      rmexcbound.b ralrimiva adantr wph cX ci vx cv cmul co caddc co vz cv cre
      cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc
      co wcel wa vz cc crab wcel vx cY cY cR caddc co cicc co wph cX ci vt cv
      cmul co caddc co vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim
      cfv cY cY cR caddc co cicc co wcel wa vz cc crab wcel vt cY cY cR caddc
      co cicc co wral cX ci vx cv cmul co caddc co vz cv cre cfv cX cX cR
      caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz
      cc crab wcel vx cY cY cR caddc co cicc co wral wph vz vt cR cX cY
      rmexcbound.1 rmexcbound.2 rmexcbound.3 rmexqedge4 cX ci vt cv cmul co
      caddc co vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY
      cY cR caddc co cicc co wcel wa vz cc crab wcel cX ci vx cv cmul co caddc
      co vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR
      caddc co cicc co wcel wa vz cc crab wcel vt vx cY cY cR caddc co cicc co
      vt cv vx cv wceq cX ci vt cv cmul co caddc co cX ci vx cv cmul co caddc
      co wceq cX ci vt cv cmul co caddc co vz cv cre cfv cX cX cR caddc co
      cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab
      wcel cX ci vx cv cmul co caddc co vz cv cre cfv cX cX cR caddc co cicc
      co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab wcel
      wb vt cv vx cv wceq ci vt cv cmul co ci vx cv cmul co cX caddc vt cv vx
      cv ci cmul oveq2 oveq2d cX ci vt cv cmul co caddc co cX ci vx cv cmul co
      caddc co vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY
      cY cR caddc co cicc co wcel wa vz cc crab eleq1 syl cbvralv sylib
      r19.21bi rspcdva ralrimiva cX ci vt cv cmul co caddc co cF cfv cabs cfv
      cM cle wbr cX ci vx cv cmul co caddc co cF cfv cabs cfv cM cle wbr vt vx
      cY cY cR caddc co cicc co vt cv vx cv wceq cX ci vt cv cmul co caddc co
      cF cfv cabs cfv cX ci vx cv cmul co caddc co cF cfv cabs cfv cM cle vt
      cv vx cv wceq cX ci vt cv cmul co caddc co cF cfv cX ci vx cv cmul co
      caddc co cF cfv cabs vt cv vx cv wceq cX ci vt cv cmul co caddc co cX ci
      vx cv cmul co caddc co cF vt cv vx cv wceq ci vt cv cmul co ci vx cv
      cmul co cX caddc vt cv vx cv ci cmul oveq2 oveq2d fveq2d fveq2d breq1d
      cbvralv sylibr rmexbside $.
$}

${
  $d t z j x $.
  $d t X $.
  $d t Y $.
  $d t R $.
  $d t F $.
  $d t G $.
  $d t W $.
  $d t A $.
  $d t B $.
  $d j X $.
  $d j Y $.
  $d j R $.
  $d j F $.
  $d j G $.
  $d j W $.
  $d j A $.
  $d j B $.
  $d x X $.
  $d x Y $.
  $d x R $.
  $d x F $.
  $d x G $.
  $d x W $.
  $d x A $.
  $d x B $.
  $d z X $.
  $d z Y $.
  $d z R $.
  $d x ph $.
  $d j ph $.
  rmexcline.1 $e |- ( ph -> X e. RR ) $.
  rmexcline.2 $e |- ( ph -> Y e. RR ) $.
  rmexcline.3 $e |- ( ph -> R e. RR+ ) $.
  rmexcline.4 $e |- ( ph -> F e. ( A -cn-> CC ) ) $.
  rmexcline.5 $e |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( X [,] ( X + R ) ) /\
    ( Im ` z ) e. ( Y [,] ( Y + R ) ) ) } C_ A ) $.
  rmexcline.6 $e |- ( ph -> G e. ( A -cn-> CC ) ) $.
  rmexcline.7 $e |- ( ph -> W e. ( A -cn-> CC ) ) $.
  rmexcline.8 $e |- ( ph -> B e. CC ) $.
  rmexcline.e $e |- ( ( ph /\ j e. { z e. CC | ( ( Re ` z ) e. ( X [,] ( X + R
    ) ) /\ ( Im ` z ) e. ( Y [,] ( Y + R ) ) ) } ) -> ( W ` j ) = ( ( F ` j )
    - ( B x. ( G ` j ) ) ) ) $.
  $( The scaled difference identity specialized to functions continuous on the
    square. $)
  rmexcline $p |- ( ph -> ( ( S. ( X [,] ( X + R ) ) ( W ` ( t + ( _i x. Y ) )
    ) _d t - S. ( X [,] ( X + R ) ) ( W ` ( t + ( _i x. ( Y + R ) ) ) ) _d t )
    + ( _i x. ( S. ( Y [,] ( Y + R ) ) ( W ` ( ( X + R ) + ( _i x. t ) ) ) _d
    t - S. ( Y [,] ( Y + R ) ) ( W ` ( X + ( _i x. t ) ) ) _d t ) ) ) = ( ( (
    S. ( X [,] ( X + R ) ) ( F ` ( t + ( _i x. Y ) ) ) _d t - S. ( X [,] ( X +
    R ) ) ( F ` ( t + ( _i x. ( Y + R ) ) ) ) _d t ) + ( _i x. ( S. ( Y [,] (
    Y + R ) ) ( F ` ( ( X + R ) + ( _i x. t ) ) ) _d t - S. ( Y [,] ( Y + R )
    ) ( F ` ( X + ( _i x. t ) ) ) _d t ) ) ) - ( B x. ( ( S. ( X [,] ( X + R )
    ) ( G ` ( t + ( _i x. Y ) ) ) _d t - S. ( X [,] ( X + R ) ) ( G ` ( t + (
    _i x. ( Y + R ) ) ) ) _d t ) + ( _i x. ( S. ( Y [,] ( Y + R ) ) ( G ` ( (
    X + R ) + ( _i x. t ) ) ) _d t - S. ( Y [,] ( Y + R ) ) ( G ` ( X + ( _i
    x. t ) ) ) _d t ) ) ) ) ) ) $=
    wph vt cA cB cR cF cG cW cX cY rmexcline.1 rmexcline.2 rmexcline.3
      rmexcline.4 wph vz vt cA cR cX cY rmexcline.1 rmexcline.2 rmexcline.3
      rmexcline.5 rmexside1 wph vz vt cA cR cX cY rmexcline.1 rmexcline.2
      rmexcline.3 rmexcline.5 rmexside2 wph vz vt cA cR cX cY rmexcline.1
      rmexcline.2 rmexcline.3 rmexcline.5 rmexside3 wph vz vt cA cR cX cY
      rmexcline.1 rmexcline.2 rmexcline.3 rmexcline.5 rmexside4 rmexcline.6
      rmexcline.8 wph vx cv ci cY cmul co caddc co cW cfv vx cv ci cY cmul co
      caddc co cF cfv cB vx cv ci cY cmul co caddc co cG cfv cmul co cmin co
      wceq vx cX cX cR caddc co cicc co wral vt cv ci cY cmul co caddc co cW
      cfv vt cv ci cY cmul co caddc co cF cfv cB vt cv ci cY cmul co caddc co
      cG cfv cmul co cmin co wceq vt cX cX cR caddc co cicc co wral wph vx cv
      ci cY cmul co caddc co cW cfv vx cv ci cY cmul co caddc co cF cfv cB vx
      cv ci cY cmul co caddc co cG cfv cmul co cmin co wceq vx cX cX cR caddc
      co cicc co wph vx cv cX cX cR caddc co cicc co wcel wa vj cv cW cfv vj
      cv cF cfv cB vj cv cG cfv cmul co cmin co wceq vx cv ci cY cmul co caddc
      co cW cfv vx cv ci cY cmul co caddc co cF cfv cB vx cv ci cY cmul co
      caddc co cG cfv cmul co cmin co wceq vj vz cv cre cfv cX cX cR caddc co
      cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab
      vx cv ci cY cmul co caddc co vj cv vx cv ci cY cmul co caddc co wceq vj
      cv cW cfv vx cv ci cY cmul co caddc co cW cfv vj cv cF cfv cB vj cv cG
      cfv cmul co cmin co vx cv ci cY cmul co caddc co cF cfv cB vx cv ci cY
      cmul co caddc co cG cfv cmul co cmin co vj cv vx cv ci cY cmul co caddc
      co wceq vj cv vx cv ci cY cmul co caddc co cW vj cv vx cv ci cY cmul co
      caddc co wceq id fveq2d vj cv vx cv ci cY cmul co caddc co wceq vj cv cF
      cfv vx cv ci cY cmul co caddc co cF cfv cB vj cv cG cfv cmul co cB vx cv
      ci cY cmul co caddc co cG cfv cmul co cmin vj cv vx cv ci cY cmul co
      caddc co wceq vj cv vx cv ci cY cmul co caddc co cF vj cv vx cv ci cY
      cmul co caddc co wceq id fveq2d vj cv vx cv ci cY cmul co caddc co wceq
      vj cv cG cfv vx cv ci cY cmul co caddc co cG cfv cB cmul vj cv vx cv ci
      cY cmul co caddc co wceq vj cv vx cv ci cY cmul co caddc co cG vj cv vx
      cv ci cY cmul co caddc co wceq id fveq2d oveq2d oveq12d eqeq12d wph vj
      cv cW cfv vj cv cF cfv cB vj cv cG cfv cmul co cmin co wceq vj vz cv cre
      cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc
      co wcel wa vz cc crab wral vx cv cX cX cR caddc co cicc co wcel wph vj
      cv cW cfv vj cv cF cfv cB vj cv cG cfv cmul co cmin co wceq vj vz cv cre
      cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc
      co wcel wa vz cc crab rmexcline.e ralrimiva adantr wph vx cv ci cY cmul
      co caddc co vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv
      cY cY cR caddc co cicc co wcel wa vz cc crab wcel vx cX cX cR caddc co
      cicc co wph vt cv ci cY cmul co caddc co vz cv cre cfv cX cX cR caddc co
      cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab
      wcel vt cX cX cR caddc co cicc co wral vx cv ci cY cmul co caddc co vz
      cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc
      co cicc co wcel wa vz cc crab wcel vx cX cX cR caddc co cicc co wral wph
      vz vt cR cX cY rmexcline.1 rmexcline.2 rmexcline.3 rmexqedge1 vt cv ci
      cY cmul co caddc co vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv
      cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab wcel vx cv ci cY
      cmul co caddc co vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim
      cfv cY cY cR caddc co cicc co wcel wa vz cc crab wcel vt vx cX cX cR
      caddc co cicc co vt cv vx cv wceq vt cv ci cY cmul co caddc co vx cv ci
      cY cmul co caddc co wceq vt cv ci cY cmul co caddc co vz cv cre cfv cX
      cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel
      wa vz cc crab wcel vx cv ci cY cmul co caddc co vz cv cre cfv cX cX cR
      caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz
      cc crab wcel wb vt cv vx cv ci cY cmul co caddc oveq1 vt cv ci cY cmul
      co caddc co vx cv ci cY cmul co caddc co vz cv cre cfv cX cX cR caddc co
      cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab
      eleq1 syl cbvralv sylib r19.21bi rspcdva ralrimiva vt cv ci cY cmul co
      caddc co cW cfv vt cv ci cY cmul co caddc co cF cfv cB vt cv ci cY cmul
      co caddc co cG cfv cmul co cmin co wceq vx cv ci cY cmul co caddc co cW
      cfv vx cv ci cY cmul co caddc co cF cfv cB vx cv ci cY cmul co caddc co
      cG cfv cmul co cmin co wceq vt vx cX cX cR caddc co cicc co vt cv vx cv
      wceq vt cv ci cY cmul co caddc co cW cfv vx cv ci cY cmul co caddc co cW
      cfv vt cv ci cY cmul co caddc co cF cfv cB vt cv ci cY cmul co caddc co
      cG cfv cmul co cmin co vx cv ci cY cmul co caddc co cF cfv cB vx cv ci
      cY cmul co caddc co cG cfv cmul co cmin co vt cv vx cv wceq vt cv ci cY
      cmul co caddc co vx cv ci cY cmul co caddc co cW vt cv vx cv ci cY cmul
      co caddc oveq1 fveq2d vt cv vx cv wceq vt cv ci cY cmul co caddc co cF
      cfv vx cv ci cY cmul co caddc co cF cfv cB vt cv ci cY cmul co caddc co
      cG cfv cmul co cB vx cv ci cY cmul co caddc co cG cfv cmul co cmin vt cv
      vx cv wceq vt cv ci cY cmul co caddc co vx cv ci cY cmul co caddc co cF
      vt cv vx cv ci cY cmul co caddc oveq1 fveq2d vt cv vx cv wceq vt cv ci
      cY cmul co caddc co cG cfv vx cv ci cY cmul co caddc co cG cfv cB cmul
      vt cv vx cv wceq vt cv ci cY cmul co caddc co vx cv ci cY cmul co caddc
      co cG vt cv vx cv ci cY cmul co caddc oveq1 fveq2d oveq2d oveq12d
      eqeq12d cbvralv sylibr wph vx cv ci cY cR caddc co cmul co caddc co cW
      cfv vx cv ci cY cR caddc co cmul co caddc co cF cfv cB vx cv ci cY cR
      caddc co cmul co caddc co cG cfv cmul co cmin co wceq vx cX cX cR caddc
      co cicc co wral vt cv ci cY cR caddc co cmul co caddc co cW cfv vt cv ci
      cY cR caddc co cmul co caddc co cF cfv cB vt cv ci cY cR caddc co cmul
      co caddc co cG cfv cmul co cmin co wceq vt cX cX cR caddc co cicc co
      wral wph vx cv ci cY cR caddc co cmul co caddc co cW cfv vx cv ci cY cR
      caddc co cmul co caddc co cF cfv cB vx cv ci cY cR caddc co cmul co
      caddc co cG cfv cmul co cmin co wceq vx cX cX cR caddc co cicc co wph vx
      cv cX cX cR caddc co cicc co wcel wa vj cv cW cfv vj cv cF cfv cB vj cv
      cG cfv cmul co cmin co wceq vx cv ci cY cR caddc co cmul co caddc co cW
      cfv vx cv ci cY cR caddc co cmul co caddc co cF cfv cB vx cv ci cY cR
      caddc co cmul co caddc co cG cfv cmul co cmin co wceq vj vz cv cre cfv
      cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co
      wcel wa vz cc crab vx cv ci cY cR caddc co cmul co caddc co vj cv vx cv
      ci cY cR caddc co cmul co caddc co wceq vj cv cW cfv vx cv ci cY cR
      caddc co cmul co caddc co cW cfv vj cv cF cfv cB vj cv cG cfv cmul co
      cmin co vx cv ci cY cR caddc co cmul co caddc co cF cfv cB vx cv ci cY
      cR caddc co cmul co caddc co cG cfv cmul co cmin co vj cv vx cv ci cY cR
      caddc co cmul co caddc co wceq vj cv vx cv ci cY cR caddc co cmul co
      caddc co cW vj cv vx cv ci cY cR caddc co cmul co caddc co wceq id
      fveq2d vj cv vx cv ci cY cR caddc co cmul co caddc co wceq vj cv cF cfv
      vx cv ci cY cR caddc co cmul co caddc co cF cfv cB vj cv cG cfv cmul co
      cB vx cv ci cY cR caddc co cmul co caddc co cG cfv cmul co cmin vj cv vx
      cv ci cY cR caddc co cmul co caddc co wceq vj cv vx cv ci cY cR caddc co
      cmul co caddc co cF vj cv vx cv ci cY cR caddc co cmul co caddc co wceq
      id fveq2d vj cv vx cv ci cY cR caddc co cmul co caddc co wceq vj cv cG
      cfv vx cv ci cY cR caddc co cmul co caddc co cG cfv cB cmul vj cv vx cv
      ci cY cR caddc co cmul co caddc co wceq vj cv vx cv ci cY cR caddc co
      cmul co caddc co cG vj cv vx cv ci cY cR caddc co cmul co caddc co wceq
      id fveq2d oveq2d oveq12d eqeq12d wph vj cv cW cfv vj cv cF cfv cB vj cv
      cG cfv cmul co cmin co wceq vj vz cv cre cfv cX cX cR caddc co cicc co
      wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab wral vx
      cv cX cX cR caddc co cicc co wcel wph vj cv cW cfv vj cv cF cfv cB vj cv
      cG cfv cmul co cmin co wceq vj vz cv cre cfv cX cX cR caddc co cicc co
      wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab
      rmexcline.e ralrimiva adantr wph vx cv ci cY cR caddc co cmul co caddc
      co vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR
      caddc co cicc co wcel wa vz cc crab wcel vx cX cX cR caddc co cicc co
      wph vt cv ci cY cR caddc co cmul co caddc co vz cv cre cfv cX cX cR
      caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz
      cc crab wcel vt cX cX cR caddc co cicc co wral vx cv ci cY cR caddc co
      cmul co caddc co vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim
      cfv cY cY cR caddc co cicc co wcel wa vz cc crab wcel vx cX cX cR caddc
      co cicc co wral wph vz vt cR cX cY rmexcline.1 rmexcline.2 rmexcline.3
      rmexqedge2 vt cv ci cY cR caddc co cmul co caddc co vz cv cre cfv cX cX
      cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa
      vz cc crab wcel vx cv ci cY cR caddc co cmul co caddc co vz cv cre cfv
      cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co
      wcel wa vz cc crab wcel vt vx cX cX cR caddc co cicc co vt cv vx cv wceq
      vt cv ci cY cR caddc co cmul co caddc co vx cv ci cY cR caddc co cmul co
      caddc co wceq vt cv ci cY cR caddc co cmul co caddc co vz cv cre cfv cX
      cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel
      wa vz cc crab wcel vx cv ci cY cR caddc co cmul co caddc co vz cv cre
      cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc
      co wcel wa vz cc crab wcel wb vt cv vx cv ci cY cR caddc co cmul co
      caddc oveq1 vt cv ci cY cR caddc co cmul co caddc co vx cv ci cY cR
      caddc co cmul co caddc co vz cv cre cfv cX cX cR caddc co cicc co wcel
      vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab eleq1 syl
      cbvralv sylib r19.21bi rspcdva ralrimiva vt cv ci cY cR caddc co cmul co
      caddc co cW cfv vt cv ci cY cR caddc co cmul co caddc co cF cfv cB vt cv
      ci cY cR caddc co cmul co caddc co cG cfv cmul co cmin co wceq vx cv ci
      cY cR caddc co cmul co caddc co cW cfv vx cv ci cY cR caddc co cmul co
      caddc co cF cfv cB vx cv ci cY cR caddc co cmul co caddc co cG cfv cmul
      co cmin co wceq vt vx cX cX cR caddc co cicc co vt cv vx cv wceq vt cv
      ci cY cR caddc co cmul co caddc co cW cfv vx cv ci cY cR caddc co cmul
      co caddc co cW cfv vt cv ci cY cR caddc co cmul co caddc co cF cfv cB vt
      cv ci cY cR caddc co cmul co caddc co cG cfv cmul co cmin co vx cv ci cY
      cR caddc co cmul co caddc co cF cfv cB vx cv ci cY cR caddc co cmul co
      caddc co cG cfv cmul co cmin co vt cv vx cv wceq vt cv ci cY cR caddc co
      cmul co caddc co vx cv ci cY cR caddc co cmul co caddc co cW vt cv vx cv
      ci cY cR caddc co cmul co caddc oveq1 fveq2d vt cv vx cv wceq vt cv ci
      cY cR caddc co cmul co caddc co cF cfv vx cv ci cY cR caddc co cmul co
      caddc co cF cfv cB vt cv ci cY cR caddc co cmul co caddc co cG cfv cmul
      co cB vx cv ci cY cR caddc co cmul co caddc co cG cfv cmul co cmin vt cv
      vx cv wceq vt cv ci cY cR caddc co cmul co caddc co vx cv ci cY cR caddc
      co cmul co caddc co cF vt cv vx cv ci cY cR caddc co cmul co caddc oveq1
      fveq2d vt cv vx cv wceq vt cv ci cY cR caddc co cmul co caddc co cG cfv
      vx cv ci cY cR caddc co cmul co caddc co cG cfv cB cmul vt cv vx cv wceq
      vt cv ci cY cR caddc co cmul co caddc co vx cv ci cY cR caddc co cmul co
      caddc co cG vt cv vx cv ci cY cR caddc co cmul co caddc oveq1 fveq2d
      oveq2d oveq12d eqeq12d cbvralv sylibr wph cX cR caddc co ci vx cv cmul
      co caddc co cW cfv cX cR caddc co ci vx cv cmul co caddc co cF cfv cB cX
      cR caddc co ci vx cv cmul co caddc co cG cfv cmul co cmin co wceq vx cY
      cY cR caddc co cicc co wral cX cR caddc co ci vt cv cmul co caddc co cW
      cfv cX cR caddc co ci vt cv cmul co caddc co cF cfv cB cX cR caddc co ci
      vt cv cmul co caddc co cG cfv cmul co cmin co wceq vt cY cY cR caddc co
      cicc co wral wph cX cR caddc co ci vx cv cmul co caddc co cW cfv cX cR
      caddc co ci vx cv cmul co caddc co cF cfv cB cX cR caddc co ci vx cv
      cmul co caddc co cG cfv cmul co cmin co wceq vx cY cY cR caddc co cicc
      co wph vx cv cY cY cR caddc co cicc co wcel wa vj cv cW cfv vj cv cF cfv
      cB vj cv cG cfv cmul co cmin co wceq cX cR caddc co ci vx cv cmul co
      caddc co cW cfv cX cR caddc co ci vx cv cmul co caddc co cF cfv cB cX cR
      caddc co ci vx cv cmul co caddc co cG cfv cmul co cmin co wceq vj vz cv
      cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co
      cicc co wcel wa vz cc crab cX cR caddc co ci vx cv cmul co caddc co vj
      cv cX cR caddc co ci vx cv cmul co caddc co wceq vj cv cW cfv cX cR
      caddc co ci vx cv cmul co caddc co cW cfv vj cv cF cfv cB vj cv cG cfv
      cmul co cmin co cX cR caddc co ci vx cv cmul co caddc co cF cfv cB cX cR
      caddc co ci vx cv cmul co caddc co cG cfv cmul co cmin co vj cv cX cR
      caddc co ci vx cv cmul co caddc co wceq vj cv cX cR caddc co ci vx cv
      cmul co caddc co cW vj cv cX cR caddc co ci vx cv cmul co caddc co wceq
      id fveq2d vj cv cX cR caddc co ci vx cv cmul co caddc co wceq vj cv cF
      cfv cX cR caddc co ci vx cv cmul co caddc co cF cfv cB vj cv cG cfv cmul
      co cB cX cR caddc co ci vx cv cmul co caddc co cG cfv cmul co cmin vj cv
      cX cR caddc co ci vx cv cmul co caddc co wceq vj cv cX cR caddc co ci vx
      cv cmul co caddc co cF vj cv cX cR caddc co ci vx cv cmul co caddc co
      wceq id fveq2d vj cv cX cR caddc co ci vx cv cmul co caddc co wceq vj cv
      cG cfv cX cR caddc co ci vx cv cmul co caddc co cG cfv cB cmul vj cv cX
      cR caddc co ci vx cv cmul co caddc co wceq vj cv cX cR caddc co ci vx cv
      cmul co caddc co cG vj cv cX cR caddc co ci vx cv cmul co caddc co wceq
      id fveq2d oveq2d oveq12d eqeq12d wph vj cv cW cfv vj cv cF cfv cB vj cv
      cG cfv cmul co cmin co wceq vj vz cv cre cfv cX cX cR caddc co cicc co
      wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab wral vx
      cv cY cY cR caddc co cicc co wcel wph vj cv cW cfv vj cv cF cfv cB vj cv
      cG cfv cmul co cmin co wceq vj vz cv cre cfv cX cX cR caddc co cicc co
      wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab
      rmexcline.e ralrimiva adantr wph cX cR caddc co ci vx cv cmul co caddc
      co vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR
      caddc co cicc co wcel wa vz cc crab wcel vx cY cY cR caddc co cicc co
      wph cX cR caddc co ci vt cv cmul co caddc co vz cv cre cfv cX cX cR
      caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz
      cc crab wcel vt cY cY cR caddc co cicc co wral cX cR caddc co ci vx cv
      cmul co caddc co vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim
      cfv cY cY cR caddc co cicc co wcel wa vz cc crab wcel vx cY cY cR caddc
      co cicc co wral wph vz vt cR cX cY rmexcline.1 rmexcline.2 rmexcline.3
      rmexqedge3 cX cR caddc co ci vt cv cmul co caddc co vz cv cre cfv cX cX
      cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa
      vz cc crab wcel cX cR caddc co ci vx cv cmul co caddc co vz cv cre cfv
      cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co
      wcel wa vz cc crab wcel vt vx cY cY cR caddc co cicc co vt cv vx cv wceq
      cX cR caddc co ci vt cv cmul co caddc co cX cR caddc co ci vx cv cmul co
      caddc co wceq cX cR caddc co ci vt cv cmul co caddc co vz cv cre cfv cX
      cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel
      wa vz cc crab wcel cX cR caddc co ci vx cv cmul co caddc co vz cv cre
      cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc
      co wcel wa vz cc crab wcel wb vt cv vx cv wceq ci vt cv cmul co ci vx cv
      cmul co cX cR caddc co caddc vt cv vx cv ci cmul oveq2 oveq2d cX cR
      caddc co ci vt cv cmul co caddc co cX cR caddc co ci vx cv cmul co caddc
      co vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR
      caddc co cicc co wcel wa vz cc crab eleq1 syl cbvralv sylib r19.21bi
      rspcdva ralrimiva cX cR caddc co ci vt cv cmul co caddc co cW cfv cX cR
      caddc co ci vt cv cmul co caddc co cF cfv cB cX cR caddc co ci vt cv
      cmul co caddc co cG cfv cmul co cmin co wceq cX cR caddc co ci vx cv
      cmul co caddc co cW cfv cX cR caddc co ci vx cv cmul co caddc co cF cfv
      cB cX cR caddc co ci vx cv cmul co caddc co cG cfv cmul co cmin co wceq
      vt vx cY cY cR caddc co cicc co vt cv vx cv wceq cX cR caddc co ci vt cv
      cmul co caddc co cW cfv cX cR caddc co ci vx cv cmul co caddc co cW cfv
      cX cR caddc co ci vt cv cmul co caddc co cF cfv cB cX cR caddc co ci vt
      cv cmul co caddc co cG cfv cmul co cmin co cX cR caddc co ci vx cv cmul
      co caddc co cF cfv cB cX cR caddc co ci vx cv cmul co caddc co cG cfv
      cmul co cmin co vt cv vx cv wceq cX cR caddc co ci vt cv cmul co caddc
      co cX cR caddc co ci vx cv cmul co caddc co cW vt cv vx cv wceq ci vt cv
      cmul co ci vx cv cmul co cX cR caddc co caddc vt cv vx cv ci cmul oveq2
      oveq2d fveq2d vt cv vx cv wceq cX cR caddc co ci vt cv cmul co caddc co
      cF cfv cX cR caddc co ci vx cv cmul co caddc co cF cfv cB cX cR caddc co
      ci vt cv cmul co caddc co cG cfv cmul co cB cX cR caddc co ci vx cv cmul
      co caddc co cG cfv cmul co cmin vt cv vx cv wceq cX cR caddc co ci vt cv
      cmul co caddc co cX cR caddc co ci vx cv cmul co caddc co cF vt cv vx cv
      wceq ci vt cv cmul co ci vx cv cmul co cX cR caddc co caddc vt cv vx cv
      ci cmul oveq2 oveq2d fveq2d vt cv vx cv wceq cX cR caddc co ci vt cv
      cmul co caddc co cG cfv cX cR caddc co ci vx cv cmul co caddc co cG cfv
      cB cmul vt cv vx cv wceq cX cR caddc co ci vt cv cmul co caddc co cX cR
      caddc co ci vx cv cmul co caddc co cG vt cv vx cv wceq ci vt cv cmul co
      ci vx cv cmul co cX cR caddc co caddc vt cv vx cv ci cmul oveq2 oveq2d
      fveq2d oveq2d oveq12d eqeq12d cbvralv sylibr wph cX ci vx cv cmul co
      caddc co cW cfv cX ci vx cv cmul co caddc co cF cfv cB cX ci vx cv cmul
      co caddc co cG cfv cmul co cmin co wceq vx cY cY cR caddc co cicc co
      wral cX ci vt cv cmul co caddc co cW cfv cX ci vt cv cmul co caddc co cF
      cfv cB cX ci vt cv cmul co caddc co cG cfv cmul co cmin co wceq vt cY cY
      cR caddc co cicc co wral wph cX ci vx cv cmul co caddc co cW cfv cX ci
      vx cv cmul co caddc co cF cfv cB cX ci vx cv cmul co caddc co cG cfv
      cmul co cmin co wceq vx cY cY cR caddc co cicc co wph vx cv cY cY cR
      caddc co cicc co wcel wa vj cv cW cfv vj cv cF cfv cB vj cv cG cfv cmul
      co cmin co wceq cX ci vx cv cmul co caddc co cW cfv cX ci vx cv cmul co
      caddc co cF cfv cB cX ci vx cv cmul co caddc co cG cfv cmul co cmin co
      wceq vj vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY
      cR caddc co cicc co wcel wa vz cc crab cX ci vx cv cmul co caddc co vj
      cv cX ci vx cv cmul co caddc co wceq vj cv cW cfv cX ci vx cv cmul co
      caddc co cW cfv vj cv cF cfv cB vj cv cG cfv cmul co cmin co cX ci vx cv
      cmul co caddc co cF cfv cB cX ci vx cv cmul co caddc co cG cfv cmul co
      cmin co vj cv cX ci vx cv cmul co caddc co wceq vj cv cX ci vx cv cmul
      co caddc co cW vj cv cX ci vx cv cmul co caddc co wceq id fveq2d vj cv
      cX ci vx cv cmul co caddc co wceq vj cv cF cfv cX ci vx cv cmul co caddc
      co cF cfv cB vj cv cG cfv cmul co cB cX ci vx cv cmul co caddc co cG cfv
      cmul co cmin vj cv cX ci vx cv cmul co caddc co wceq vj cv cX ci vx cv
      cmul co caddc co cF vj cv cX ci vx cv cmul co caddc co wceq id fveq2d vj
      cv cX ci vx cv cmul co caddc co wceq vj cv cG cfv cX ci vx cv cmul co
      caddc co cG cfv cB cmul vj cv cX ci vx cv cmul co caddc co wceq vj cv cX
      ci vx cv cmul co caddc co cG vj cv cX ci vx cv cmul co caddc co wceq id
      fveq2d oveq2d oveq12d eqeq12d wph vj cv cW cfv vj cv cF cfv cB vj cv cG
      cfv cmul co cmin co wceq vj vz cv cre cfv cX cX cR caddc co cicc co wcel
      vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab wral vx cv cY
      cY cR caddc co cicc co wcel wph vj cv cW cfv vj cv cF cfv cB vj cv cG
      cfv cmul co cmin co wceq vj vz cv cre cfv cX cX cR caddc co cicc co wcel
      vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab rmexcline.e
      ralrimiva adantr wph cX ci vx cv cmul co caddc co vz cv cre cfv cX cX cR
      caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz
      cc crab wcel vx cY cY cR caddc co cicc co wph cX ci vt cv cmul co caddc
      co vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR
      caddc co cicc co wcel wa vz cc crab wcel vt cY cY cR caddc co cicc co
      wral cX ci vx cv cmul co caddc co vz cv cre cfv cX cX cR caddc co cicc
      co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab wcel
      vx cY cY cR caddc co cicc co wral wph vz vt cR cX cY rmexcline.1
      rmexcline.2 rmexcline.3 rmexqedge4 cX ci vt cv cmul co caddc co vz cv
      cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co
      cicc co wcel wa vz cc crab wcel cX ci vx cv cmul co caddc co vz cv cre
      cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc
      co wcel wa vz cc crab wcel vt vx cY cY cR caddc co cicc co vt cv vx cv
      wceq cX ci vt cv cmul co caddc co cX ci vx cv cmul co caddc co wceq cX
      ci vt cv cmul co caddc co vz cv cre cfv cX cX cR caddc co cicc co wcel
      vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab wcel cX ci vx
      cv cmul co caddc co vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv
      cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab wcel wb vt cv vx cv
      wceq ci vt cv cmul co ci vx cv cmul co cX caddc vt cv vx cv ci cmul
      oveq2 oveq2d cX ci vt cv cmul co caddc co cX ci vx cv cmul co caddc co
      vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR
      caddc co cicc co wcel wa vz cc crab eleq1 syl cbvralv sylib r19.21bi
      rspcdva ralrimiva cX ci vt cv cmul co caddc co cW cfv cX ci vt cv cmul
      co caddc co cF cfv cB cX ci vt cv cmul co caddc co cG cfv cmul co cmin
      co wceq cX ci vx cv cmul co caddc co cW cfv cX ci vx cv cmul co caddc co
      cF cfv cB cX ci vx cv cmul co caddc co cG cfv cmul co cmin co wceq vt vx
      cY cY cR caddc co cicc co vt cv vx cv wceq cX ci vt cv cmul co caddc co
      cW cfv cX ci vx cv cmul co caddc co cW cfv cX ci vt cv cmul co caddc co
      cF cfv cB cX ci vt cv cmul co caddc co cG cfv cmul co cmin co cX ci vx
      cv cmul co caddc co cF cfv cB cX ci vx cv cmul co caddc co cG cfv cmul
      co cmin co vt cv vx cv wceq cX ci vt cv cmul co caddc co cX ci vx cv
      cmul co caddc co cW vt cv vx cv wceq ci vt cv cmul co ci vx cv cmul co
      cX caddc vt cv vx cv ci cmul oveq2 oveq2d fveq2d vt cv vx cv wceq cX ci
      vt cv cmul co caddc co cF cfv cX ci vx cv cmul co caddc co cF cfv cB cX
      ci vt cv cmul co caddc co cG cfv cmul co cB cX ci vx cv cmul co caddc co
      cG cfv cmul co cmin vt cv vx cv wceq cX ci vt cv cmul co caddc co cX ci
      vx cv cmul co caddc co cF vt cv vx cv wceq ci vt cv cmul co ci vx cv
      cmul co cX caddc vt cv vx cv ci cmul oveq2 oveq2d fveq2d vt cv vx cv
      wceq cX ci vt cv cmul co caddc co cG cfv cX ci vx cv cmul co caddc co cG
      cfv cB cmul vt cv vx cv wceq cX ci vt cv cmul co caddc co cX ci vx cv
      cmul co caddc co cG vt cv vx cv wceq ci vt cv cmul co ci vx cv cmul co
      cX caddc vt cv vx cv ci cmul oveq2 oveq2d fveq2d oveq2d oveq12d eqeq12d
      cbvralv sylibr rmexlside $.
$}

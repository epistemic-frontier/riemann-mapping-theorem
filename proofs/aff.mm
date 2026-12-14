${
  $d k A $.
  $d k B $.
  $d k D $.
  $d k P $.
  $d k F $.
  $d k ph $.
  rmlinearc.1 $e |- ( ph -> A C_ CC ) $.
  rmlinearc.2 $e |- ( ph -> B e. CC ) $.
  rmlinearc.3 $e |- ( ph -> D e. CC ) $.
  rmlinearc.4 $e |- ( ph -> P e. CC ) $.
  $( An affine function is continuous on every subset of the plane. $)
  rmlinearc $p |- ( ph -> ( k e. A |-> ( B + ( D x. ( k - P ) ) ) ) e. ( A
    -cn-> CC ) ) $=
    wph vk cB cD vk cv cP cmin co cmul co cA wph cB cc wcel cA cc wss cc cc
      wss vk cA cB cmpt cA cc ccncf co wcel rmlinearc.2 rmlinearc.1 wph cc
      ssidd vk cB cA cc cncfmptc syl3anc wph vk cD vk cv cP cmin co cA wph cD
      cc wcel cA cc wss cc cc wss vk cA cD cmpt cA cc ccncf co wcel
      rmlinearc.3 rmlinearc.1 wph cc ssidd vk cD cA cc cncfmptc syl3anc wph vk
      vk cv cP cA wph cA cc wss cc cc wss vk cA vk cv cmpt cA cc ccncf co wcel
      rmlinearc.1 wph cc ssidd vk cA cc cncfmptid syl2anc wph cP cc wcel cA cc
      wss cc cc wss vk cA cP cmpt cA cc ccncf co wcel rmlinearc.4 rmlinearc.1
      wph cc ssidd vk cP cA cc cncfmptc syl3anc subcncf mulcncf addcncf $.
  rmlinearw.1 $e |- ( ph -> F e. ( A -cn-> CC ) ) $.
  $( Continuity after subtracting an affine function. $)
  rmlinearw $p |- ( ph -> ( k e. A |-> ( ( F ` k ) - ( B + ( D x. ( k - P ) )
    ) ) ) e. ( A -cn-> CC ) ) $=
    wph vk vk cv cF cfv cB cD vk cv cP cmin co cmul co caddc co cA wph vk cA
      cc cA cF vk cF nfcv rmlinearw.1 wph cA ssidd cncfmptss wph cA cB cD cP
      vk rmlinearc.1 rmlinearc.2 rmlinearc.3 rmlinearc.4 rmlinearc subcncf $.
$}

${
  $d k A $.
  $d k B $.
  $d k D $.
  $d k P $.
  $d k F $.
  $d k X $.
  $d k ph $.
  rmlinfv.1 $e |- ( ph -> A C_ CC ) $.
  rmlinfv.2 $e |- ( ph -> B e. CC ) $.
  rmlinfv.3 $e |- ( ph -> D e. CC ) $.
  rmlinfv.4 $e |- ( ph -> P e. CC ) $.
  rmlinfv.5 $e |- ( ph -> X e. A ) $.
  rmlinfv $p |- ( ph -> ( ( k e. A |-> ( B + ( D x. ( k - P ) ) ) ) ` X ) = (
    B + ( D x. ( X - P ) ) ) ) $=
    wph vk cX cB cD vk cv cP cmin co cmul co caddc co cB cD cX cP cmin co cmul
      co caddc co cA vk cA cB cD vk cv cP cmin co cmul co caddc co cmpt cc wph
      vk cA cB cD vk cv cP cmin co cmul co caddc co cmpt eqidd wph vk cv cX
      wceq wa cD vk cv cP cmin co cmul co cD cX cP cmin co cmul co cB caddc
      wph vk cv cX wceq wa vk cv cP cmin co cX cP cmin co cD cmul wph vk cv cX
      wceq wa vk cv cX cP cmin wph vk cv cX wceq simpr oveq1d oveq2d oveq2d
      rmlinfv.5 wph cB cD cX cP cmin co cmul co rmlinfv.2 wph cD cX cP cmin co
      rmlinfv.3 wph cX cP wph cA cc cX rmlinfv.1 rmlinfv.5 sseldd rmlinfv.4
      subcld mulcld addcld fvmptd $.
  rmlinfvw.1 $e |- ( ph -> F : A --> CC ) $.
  rmlinfvw $p |- ( ph -> ( ( k e. A |-> ( ( F ` k ) - ( B + ( D x. ( k - P ) )
    ) ) ) ` X ) = ( ( F ` X ) - ( B + ( D x. ( X - P ) ) ) ) ) $=
    wph vk cX vk cv cF cfv cB cD vk cv cP cmin co cmul co caddc co cmin co cX
      cF cfv cB cD cX cP cmin co cmul co caddc co cmin co cA vk cA vk cv cF
      cfv cB cD vk cv cP cmin co cmul co caddc co cmin co cmpt cc wph vk cA vk
      cv cF cfv cB cD vk cv cP cmin co cmul co caddc co cmin co cmpt eqidd wph
      vk cv cX wceq wa vk cv cF cfv cX cF cfv cB cD vk cv cP cmin co cmul co
      caddc co cB cD cX cP cmin co cmul co caddc co cmin wph vk cv cX wceq wa
      vk cv cX cF wph vk cv cX wceq simpr fveq2d wph vk cv cX wceq wa cD vk cv
      cP cmin co cmul co cD cX cP cmin co cmul co cB caddc wph vk cv cX wceq
      wa vk cv cP cmin co cX cP cmin co cD cmul wph vk cv cX wceq wa vk cv cX
      cP cmin wph vk cv cX wceq simpr oveq1d oveq2d oveq2d oveq12d rmlinfv.5
      wph cX cF cfv cB cD cX cP cmin co cmul co caddc co wph cA cc cX cF
      rmlinfvw.1 rmlinfv.5 ffvelcdmd wph cB cD cX cP cmin co cmul co rmlinfv.2
      wph cD cX cP cmin co rmlinfv.3 wph cX cP wph cA cc cX rmlinfv.1
      rmlinfv.5 sseldd rmlinfv.4 subcld mulcld addcld subcld fvmptd $.
$}

${
  $d k A $.
  $d k B $.
  $d k D $.
  $d k P $.
  $d k X $.
  $d k Y $.
  $d k ph $.
  rmlindiff.1 $e |- ( ph -> A C_ CC ) $.
  rmlindiff.2 $e |- ( ph -> B e. CC ) $.
  rmlindiff.3 $e |- ( ph -> D e. CC ) $.
  rmlindiff.4 $e |- ( ph -> P e. CC ) $.
  rmlindiff.5 $e |- ( ph -> X e. A ) $.
  rmlindiff.6 $e |- ( ph -> Y e. A ) $.
  $( An affine increment depends only on the displacement. $)
  rmlindiff $p |- ( ph -> ( ( ( k e. A |-> ( B + ( D x. ( k - P ) ) ) ) ` X )
    - ( ( k e. A |-> ( B + ( D x. ( k - P ) ) ) ) ` Y ) ) = ( D x. ( X - Y ) )
    ) $=
    wph cX vk cA cB cD vk cv cP cmin co cmul co caddc co cmpt cfv cY vk cA cB
      cD vk cv cP cmin co cmul co caddc co cmpt cfv cmin co cD cX cP cmin co
      cY cP cmin co cmin co cmul co cD cX cY cmin co cmul co wph cX vk cA cB
      cD vk cv cP cmin co cmul co caddc co cmpt cfv cY vk cA cB cD vk cv cP
      cmin co cmul co caddc co cmpt cfv cmin co cD cX cP cmin co cmul co cD cY
      cP cmin co cmul co cmin co cD cX cP cmin co cY cP cmin co cmin co cmul
      co wph cX vk cA cB cD vk cv cP cmin co cmul co caddc co cmpt cfv cY vk
      cA cB cD vk cv cP cmin co cmul co caddc co cmpt cfv cmin co cB cD cX cP
      cmin co cmul co caddc co cB cD cY cP cmin co cmul co caddc co cmin co cD
      cX cP cmin co cmul co cD cY cP cmin co cmul co cmin co wph cX vk cA cB
      cD vk cv cP cmin co cmul co caddc co cmpt cfv cB cD cX cP cmin co cmul
      co caddc co cY vk cA cB cD vk cv cP cmin co cmul co caddc co cmpt cfv cB
      cD cY cP cmin co cmul co caddc co cmin wph cA cB cD cP vk cX rmlindiff.1
      rmlindiff.2 rmlindiff.3 rmlindiff.4 rmlindiff.5 rmlinfv wph cA cB cD cP
      vk cY rmlindiff.1 rmlindiff.2 rmlindiff.3 rmlindiff.4 rmlindiff.6
      rmlinfv oveq12d wph cB cD cX cP cmin co cmul co cD cY cP cmin co cmul co
      rmlindiff.2 wph cD cX cP cmin co rmlindiff.3 wph cX cP wph cA cc cX
      rmlindiff.1 rmlindiff.5 sseldd rmlindiff.4 subcld mulcld wph cD cY cP
      cmin co rmlindiff.3 wph cY cP wph cA cc cY rmlindiff.1 rmlindiff.6
      sseldd rmlindiff.4 subcld mulcld pnpcand eqtrd wph cD cX cP cmin co cY
      cP cmin co cmin co cmul co cD cX cP cmin co cmul co cD cY cP cmin co
      cmul co cmin co wph cD cX cP cmin co cY cP cmin co rmlindiff.3 wph cX cP
      wph cA cc cX rmlindiff.1 rmlindiff.5 sseldd rmlindiff.4 subcld wph cY cP
      wph cA cc cY rmlindiff.1 rmlindiff.6 sseldd rmlindiff.4 subcld subdid
      eqcomd eqtrd wph cX cP cmin co cY cP cmin co cmin co cX cY cmin co cD
      cmul wph cX cY cP wph cA cc cX rmlindiff.1 rmlindiff.5 sseldd wph cA cc
      cY rmlindiff.1 rmlindiff.6 sseldd rmlindiff.4 nnncan2d oveq2d eqtrd $.
$}

${
  $d t A $.
  $d t B $.
  $d t D $.
  $d t X $.
  $d t R $.
  $d t ph $.
  rmlength.1 $e |- ( ph -> X e. RR ) $.
  rmlength.2 $e |- ( ph -> R e. RR+ ) $.
  rmlength.3 $e |- ( ph -> D e. CC ) $.
  $( The integral of a constant on an interval of length R. $)
  rmlength $p |- ( ph -> S. ( X [,] ( X + R ) ) D _d t = ( D x. R ) ) $=
    wph vt cX cX cR caddc co cicc co cD citg cD cX cX cR caddc co cicc co cvol
      cfv cmul co cD cR cmul co wph cX cX cR caddc co cicc co cvol cdm wcel cX
      cX cR caddc co cicc co cvol cfv cr wcel cD cc wcel vt cX cX cR caddc co
      cicc co cD citg cD cX cX cR caddc co cicc co cvol cfv cmul co wceq wph
      cX cr wcel cX cR caddc co cr wcel cX cX cR caddc co cicc co cvol cdm
      wcel rmlength.1 wph cX cR rmlength.1 wph cR rmlength.2 rpred readdcld cX
      cX cR caddc co iccmbl syl2anc wph cX cr wcel cX cR caddc co cr wcel cX
      cX cR caddc co cicc co cvol cfv cr wcel rmlength.1 wph cX cR rmlength.1
      wph cR rmlength.2 rpred readdcld cX cX cR caddc co iccvolcl syl2anc
      rmlength.3 vt cX cX cR caddc co cicc co cD itgconst syl3anc wph cX cX cR
      caddc co cicc co cvol cfv cR cD cmul wph cX cX cR caddc co cicc co cvol
      cfv cX cR caddc co cX cmin co cR wph cX cr wcel cX cR caddc co cr wcel
      cX cX cR caddc co cle wbr cX cX cR caddc co cicc co cvol cfv cX cR caddc
      co cX cmin co wceq rmlength.1 wph cX cR rmlength.1 wph cR rmlength.2
      rpred readdcld wph cc0 cR cle wbr cX cX cR caddc co cle wbr wph cR
      rmlength.2 rpge0d wph cX cr wcel cR cr wcel cc0 cR cle wbr cX cX cR
      caddc co cle wbr wb rmlength.1 wph cR rmlength.2 rpred cX cR addge01
      syl2anc mpbid cX cX cR caddc co volicc syl3anc wph cX cR wph cX
      rmlength.1 recnd wph cR rmlength.2 rpcnd pncan2d eqtrd oveq2d eqtrd $.
$}

${
  $d t X $.
  $d t R $.
  $d t ph $.
  $d t D $.
  rmlinsub.1 $e |- ( ph -> X e. RR ) $.
  rmlinsub.2 $e |- ( ph -> R e. RR+ ) $.
  rmlinsub.3 $e |- ( ph -> D e. CC ) $.
  rmlinsub.4 $e |- ( ph -> ( t e. ( X [,] ( X + R ) ) |-> A ) e. L^1 ) $.
  rmlinsub.5 $e |- ( ph -> ( t e. ( X [,] ( X + R ) ) |-> B ) e. L^1 ) $.
  rmlinsub.6 $e |- ( ( ph /\ t e. ( X [,] ( X + R ) ) ) -> A e. _V ) $.
  rmlinsub.7 $e |- ( ( ph /\ t e. ( X [,] ( X + R ) ) ) -> B e. _V ) $.
  rmlinsub.8 $e |- ( ( ph /\ t e. ( X [,] ( X + R ) ) ) -> ( A - B ) = D ) $.
  $( Integrate a constant difference of two integrable edge functions. $)
  rmlinsub $p |- ( ph -> ( S. ( X [,] ( X + R ) ) A _d t - S. ( X [,] ( X + R
    ) ) B _d t ) = ( D x. R ) ) $=
    wph vt cX cX cR caddc co cicc co cA citg vt cX cX cR caddc co cicc co cB
      citg cmin co vt cX cX cR caddc co cicc co cD citg cD cR cmul co wph vt
      cX cX cR caddc co cicc co cA citg vt cX cX cR caddc co cicc co cB citg
      cmin co vt cX cX cR caddc co cicc co cA cB cmin co citg vt cX cX cR
      caddc co cicc co cD citg wph vt cX cX cR caddc co cicc co cA cB cmin co
      citg vt cX cX cR caddc co cicc co cA citg vt cX cX cR caddc co cicc co
      cB citg cmin co wph vt cX cX cR caddc co cicc co cA cB cvv rmlinsub.6
      rmlinsub.4 rmlinsub.7 rmlinsub.5 itgsub eqcomd wph vt cX cX cR caddc co
      cicc co cA cB cmin co cD rmlinsub.8 itgeq2dv eqtrd wph vt cD cR cX
      rmlinsub.1 rmlinsub.2 rmlinsub.3 rmlength eqtrd $.
$}

${
  $d k A $.
  $d k B $.
  $d k D $.
  $d k P $.
  $d k X $.
  $d k Y $.
  $d k R $.
  $d t A $.
  $d t B $.
  $d t D $.
  $d t P $.
  $d t X $.
  $d t Y $.
  $d t R $.
  $d z A $.
  $d z B $.
  $d z D $.
  $d z P $.
  $d z X $.
  $d z Y $.
  $d z R $.
  $d k t z $.
  $d k ph $.
  $d t ph $.
  rmlinh.1 $e |- ( ph -> A C_ CC ) $.
  rmlinh.2 $e |- ( ph -> B e. CC ) $.
  rmlinh.3 $e |- ( ph -> D e. CC ) $.
  rmlinh.4 $e |- ( ph -> P e. CC ) $.
  rmlinh.5 $e |- ( ph -> X e. RR ) $.
  rmlinh.6 $e |- ( ph -> Y e. RR ) $.
  rmlinh.7 $e |- ( ph -> R e. RR+ ) $.
  rmlinh.8 $e |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( X [,] ( X + R ) ) /\ (
    Im ` z ) e. ( Y [,] ( Y + R ) ) ) } C_ A ) $.
  $( Opposite edge integrals of the affine part have a constant integrand
    difference. $)
  rmlinh $p |- ( ph -> ( S. ( X [,] ( X + R ) ) ( ( k e. A |-> ( B + ( D x. (
    k - P ) ) ) ) ` ( t + ( _i x. ( Y + R ) ) ) ) _d t - S. ( X [,] ( X + R )
    ) ( ( k e. A |-> ( B + ( D x. ( k - P ) ) ) ) ` ( t + ( _i x. Y ) ) ) _d t
    ) = ( ( D x. ( _i x. R ) ) x. R ) ) $=
    wph vt vt cv ci cY cR caddc co cmul co caddc co vk cA cB cD vk cv cP cmin
      co cmul co caddc co cmpt cfv vt cv ci cY cmul co caddc co vk cA cB cD vk
      cv cP cmin co cmul co caddc co cmpt cfv cD ci cR cmul co cmul co cR cX
      rmlinh.5 rmlinh.7 wph cD ci cR cmul co rmlinh.3 wph ci cR ci cc wcel wph
      axicn a1i wph cR rmlinh.7 rpcnd mulcld mulcld wph vz vt cA cR vk cA cB
      cD vk cv cP cmin co cmul co caddc co cmpt cX cY rmlinh.5 rmlinh.6
      rmlinh.7 wph cA cB cD cP vk rmlinh.1 rmlinh.2 rmlinh.3 rmlinh.4
      rmlinearc rmlinh.8 rmexedge2 wph vz vt cA cR vk cA cB cD vk cv cP cmin
      co cmul co caddc co cmpt cX cY rmlinh.5 rmlinh.6 rmlinh.7 wph cA cB cD
      cP vk rmlinh.1 rmlinh.2 rmlinh.3 rmlinh.4 rmlinearc rmlinh.8 rmexedge1
      wph vt cv cX cX cR caddc co cicc co wcel wa vt cv ci cY cR caddc co cmul
      co caddc co vk cA cB cD vk cv cP cmin co cmul co caddc co cmpt fvexd wph
      vt cv cX cX cR caddc co cicc co wcel wa vt cv ci cY cmul co caddc co vk
      cA cB cD vk cv cP cmin co cmul co caddc co cmpt fvexd wph vt cv cX cX cR
      caddc co cicc co wcel wa vt cv ci cY cR caddc co cmul co caddc co vk cA
      cB cD vk cv cP cmin co cmul co caddc co cmpt cfv vt cv ci cY cmul co
      caddc co vk cA cB cD vk cv cP cmin co cmul co caddc co cmpt cfv cmin co
      cD vt cv ci cY cR caddc co cmul co caddc co vt cv ci cY cmul co caddc co
      cmin co cmul co cD ci cR cmul co cmul co wph vt cv cX cX cR caddc co
      cicc co wcel wa cA cB cD cP vk vt cv ci cY cR caddc co cmul co caddc co
      vt cv ci cY cmul co caddc co wph cA cc wss vt cv cX cX cR caddc co cicc
      co wcel rmlinh.1 adantr wph cB cc wcel vt cv cX cX cR caddc co cicc co
      wcel rmlinh.2 adantr wph cD cc wcel vt cv cX cX cR caddc co cicc co wcel
      rmlinh.3 adantr wph cP cc wcel vt cv cX cX cR caddc co cicc co wcel
      rmlinh.4 adantr wph vt cv ci cY cR caddc co cmul co caddc co cA wcel vt
      cX cX cR caddc co cicc co wph vz vt cA cR cX cY rmlinh.5 rmlinh.6
      rmlinh.7 rmlinh.8 rmexside2 r19.21bi wph vt cv ci cY cmul co caddc co cA
      wcel vt cX cX cR caddc co cicc co wph vz vt cA cR cX cY rmlinh.5
      rmlinh.6 rmlinh.7 rmlinh.8 rmexside1 r19.21bi rmlindiff wph vt cv cX cX
      cR caddc co cicc co wcel wa vt cv ci cY cR caddc co cmul co caddc co vt
      cv ci cY cmul co caddc co cmin co ci cR cmul co cD cmul wph vt cv cX cX
      cR caddc co cicc co wcel wa vt cv ci cY cR caddc co cmul co caddc co vt
      cv ci cY cmul co caddc co cmin co ci cY cR caddc co cY cmin co cmul co
      ci cR cmul co wph vt cv cX cX cR caddc co cicc co wcel wa vt cv ci cY cR
      caddc co cmul co caddc co vt cv ci cY cmul co caddc co cmin co ci cY cR
      caddc co cmul co ci cY cmul co cmin co ci cY cR caddc co cY cmin co cmul
      co wph vt cv cX cX cR caddc co cicc co wcel wa vt cv ci cY cR caddc co
      cmul co ci cY cmul co wph vt cv cX cX cR caddc co cicc co wcel wa vt cv
      wph cX cX cR caddc co cicc co cr vt cv wph cX cr wcel cX cR caddc co cr
      wcel cX cX cR caddc co cicc co cr wss rmlinh.5 wph cX cR rmlinh.5 wph cR
      rmlinh.7 rpred readdcld cX cX cR caddc co iccssre syl2anc sselda recnd
      wph vt cv cX cX cR caddc co cicc co wcel wa ci cY cR caddc co ci cc wcel
      wph vt cv cX cX cR caddc co cicc co wcel wa axicn a1i wph vt cv cX cX cR
      caddc co cicc co wcel wa cY cR wph vt cv cX cX cR caddc co cicc co wcel
      wa cY wph cY cr wcel vt cv cX cX cR caddc co cicc co wcel rmlinh.6
      adantr recnd wph cR cc wcel vt cv cX cX cR caddc co cicc co wcel wph cR
      rmlinh.7 rpcnd adantr addcld mulcld wph vt cv cX cX cR caddc co cicc co
      wcel wa ci cY ci cc wcel wph vt cv cX cX cR caddc co cicc co wcel wa
      axicn a1i wph vt cv cX cX cR caddc co cicc co wcel wa cY wph cY cr wcel
      vt cv cX cX cR caddc co cicc co wcel rmlinh.6 adantr recnd mulcld
      pnpcand wph vt cv cX cX cR caddc co cicc co wcel wa ci cY cR caddc co cY
      cmin co cmul co ci cY cR caddc co cmul co ci cY cmul co cmin co wph vt
      cv cX cX cR caddc co cicc co wcel wa ci cY cR caddc co cY ci cc wcel wph
      vt cv cX cX cR caddc co cicc co wcel wa axicn a1i wph vt cv cX cX cR
      caddc co cicc co wcel wa cY cR wph vt cv cX cX cR caddc co cicc co wcel
      wa cY wph cY cr wcel vt cv cX cX cR caddc co cicc co wcel rmlinh.6
      adantr recnd wph cR cc wcel vt cv cX cX cR caddc co cicc co wcel wph cR
      rmlinh.7 rpcnd adantr addcld wph vt cv cX cX cR caddc co cicc co wcel wa
      cY wph cY cr wcel vt cv cX cX cR caddc co cicc co wcel rmlinh.6 adantr
      recnd subdid eqcomd eqtrd wph vt cv cX cX cR caddc co cicc co wcel wa cY
      cR caddc co cY cmin co cR ci cmul wph vt cv cX cX cR caddc co cicc co
      wcel wa cY cR wph vt cv cX cX cR caddc co cicc co wcel wa cY wph cY cr
      wcel vt cv cX cX cR caddc co cicc co wcel rmlinh.6 adantr recnd wph cR
      cc wcel vt cv cX cX cR caddc co cicc co wcel wph cR rmlinh.7 rpcnd
      adantr pncan2d oveq2d eqtrd oveq2d eqtrd rmlinsub $.
$}

${
  $d k A $.
  $d k B $.
  $d k D $.
  $d k P $.
  $d k X $.
  $d k Y $.
  $d k R $.
  $d t A $.
  $d t B $.
  $d t D $.
  $d t P $.
  $d t X $.
  $d t Y $.
  $d t R $.
  $d z A $.
  $d z B $.
  $d z D $.
  $d z P $.
  $d z X $.
  $d z Y $.
  $d z R $.
  $d k t z $.
  $d k ph $.
  $d t ph $.
  rmlinvv.1 $e |- ( ph -> A C_ CC ) $.
  rmlinvv.2 $e |- ( ph -> B e. CC ) $.
  rmlinvv.3 $e |- ( ph -> D e. CC ) $.
  rmlinvv.4 $e |- ( ph -> P e. CC ) $.
  rmlinvv.5 $e |- ( ph -> X e. RR ) $.
  rmlinvv.6 $e |- ( ph -> Y e. RR ) $.
  rmlinvv.7 $e |- ( ph -> R e. RR+ ) $.
  rmlinvv.8 $e |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( X [,] ( X + R ) ) /\ (
    Im ` z ) e. ( Y [,] ( Y + R ) ) ) } C_ A ) $.
  $( Opposite edge integrals of the affine part have a constant integrand
    difference. $)
  rmlinvv $p |- ( ph -> ( S. ( Y [,] ( Y + R ) ) ( ( k e. A |-> ( B + ( D x. (
    k - P ) ) ) ) ` ( ( X + R ) + ( _i x. t ) ) ) _d t - S. ( Y [,] ( Y + R )
    ) ( ( k e. A |-> ( B + ( D x. ( k - P ) ) ) ) ` ( X + ( _i x. t ) ) ) _d t
    ) = ( ( D x. R ) x. R ) ) $=
    wph vt cX cR caddc co ci vt cv cmul co caddc co vk cA cB cD vk cv cP cmin
      co cmul co caddc co cmpt cfv cX ci vt cv cmul co caddc co vk cA cB cD vk
      cv cP cmin co cmul co caddc co cmpt cfv cD cR cmul co cR cY rmlinvv.6
      rmlinvv.7 wph cD cR rmlinvv.3 wph cR rmlinvv.7 rpcnd mulcld wph vz vt cA
      cR vk cA cB cD vk cv cP cmin co cmul co caddc co cmpt cX cY rmlinvv.5
      rmlinvv.6 rmlinvv.7 wph cA cB cD cP vk rmlinvv.1 rmlinvv.2 rmlinvv.3
      rmlinvv.4 rmlinearc rmlinvv.8 rmexedge3 wph vz vt cA cR vk cA cB cD vk
      cv cP cmin co cmul co caddc co cmpt cX cY rmlinvv.5 rmlinvv.6 rmlinvv.7
      wph cA cB cD cP vk rmlinvv.1 rmlinvv.2 rmlinvv.3 rmlinvv.4 rmlinearc
      rmlinvv.8 rmexedge4 wph vt cv cY cY cR caddc co cicc co wcel wa cX cR
      caddc co ci vt cv cmul co caddc co vk cA cB cD vk cv cP cmin co cmul co
      caddc co cmpt fvexd wph vt cv cY cY cR caddc co cicc co wcel wa cX ci vt
      cv cmul co caddc co vk cA cB cD vk cv cP cmin co cmul co caddc co cmpt
      fvexd wph vt cv cY cY cR caddc co cicc co wcel wa cX cR caddc co ci vt
      cv cmul co caddc co vk cA cB cD vk cv cP cmin co cmul co caddc co cmpt
      cfv cX ci vt cv cmul co caddc co vk cA cB cD vk cv cP cmin co cmul co
      caddc co cmpt cfv cmin co cD cX cR caddc co ci vt cv cmul co caddc co cX
      ci vt cv cmul co caddc co cmin co cmul co cD cR cmul co wph vt cv cY cY
      cR caddc co cicc co wcel wa cA cB cD cP vk cX cR caddc co ci vt cv cmul
      co caddc co cX ci vt cv cmul co caddc co wph cA cc wss vt cv cY cY cR
      caddc co cicc co wcel rmlinvv.1 adantr wph cB cc wcel vt cv cY cY cR
      caddc co cicc co wcel rmlinvv.2 adantr wph cD cc wcel vt cv cY cY cR
      caddc co cicc co wcel rmlinvv.3 adantr wph cP cc wcel vt cv cY cY cR
      caddc co cicc co wcel rmlinvv.4 adantr wph cX cR caddc co ci vt cv cmul
      co caddc co cA wcel vt cY cY cR caddc co cicc co wph vz vt cA cR cX cY
      rmlinvv.5 rmlinvv.6 rmlinvv.7 rmlinvv.8 rmexside3 r19.21bi wph cX ci vt
      cv cmul co caddc co cA wcel vt cY cY cR caddc co cicc co wph vz vt cA cR
      cX cY rmlinvv.5 rmlinvv.6 rmlinvv.7 rmlinvv.8 rmexside4 r19.21bi
      rmlindiff wph vt cv cY cY cR caddc co cicc co wcel wa cX cR caddc co ci
      vt cv cmul co caddc co cX ci vt cv cmul co caddc co cmin co cR cD cmul
      wph vt cv cY cY cR caddc co cicc co wcel wa cX cR caddc co ci vt cv cmul
      co caddc co cX ci vt cv cmul co caddc co cmin co cX cR caddc co cX cmin
      co cR wph vt cv cY cY cR caddc co cicc co wcel wa cX cR caddc co cX ci
      vt cv cmul co wph vt cv cY cY cR caddc co cicc co wcel wa cX cR wph vt
      cv cY cY cR caddc co cicc co wcel wa cX wph cX cr wcel vt cv cY cY cR
      caddc co cicc co wcel rmlinvv.5 adantr recnd wph cR cc wcel vt cv cY cY
      cR caddc co cicc co wcel wph cR rmlinvv.7 rpcnd adantr addcld wph vt cv
      cY cY cR caddc co cicc co wcel wa cX wph cX cr wcel vt cv cY cY cR caddc
      co cicc co wcel rmlinvv.5 adantr recnd wph vt cv cY cY cR caddc co cicc
      co wcel wa ci vt cv ci cc wcel wph vt cv cY cY cR caddc co cicc co wcel
      wa axicn a1i wph vt cv cY cY cR caddc co cicc co wcel wa vt cv wph cY cY
      cR caddc co cicc co cr vt cv wph cY cr wcel cY cR caddc co cr wcel cY cY
      cR caddc co cicc co cr wss rmlinvv.6 wph cY cR rmlinvv.6 wph cR
      rmlinvv.7 rpred readdcld cY cY cR caddc co iccssre syl2anc sselda recnd
      mulcld pnpcan2d wph vt cv cY cY cR caddc co cicc co wcel wa cX cR wph vt
      cv cY cY cR caddc co cicc co wcel wa cX wph cX cr wcel vt cv cY cY cR
      caddc co cicc co wcel rmlinvv.5 adantr recnd wph cR cc wcel vt cv cY cY
      cR caddc co cicc co wcel wph cR rmlinvv.7 rpcnd adantr pncan2d eqtrd
      oveq2d eqtrd rmlinsub $.
$}

${
  $d k A $.
  $d k B $.
  $d k D $.
  $d k P $.
  $d k X $.
  $d k Y $.
  $d k R $.
  $d t A $.
  $d t B $.
  $d t D $.
  $d t P $.
  $d t X $.
  $d t Y $.
  $d t R $.
  $d z A $.
  $d z B $.
  $d z D $.
  $d z P $.
  $d z X $.
  $d z Y $.
  $d z R $.
  $d k t z $.
  $d k ph $.
  $d t ph $.
  rmlinzero.1 $e |- ( ph -> A C_ CC ) $.
  rmlinzero.2 $e |- ( ph -> B e. CC ) $.
  rmlinzero.3 $e |- ( ph -> D e. CC ) $.
  rmlinzero.4 $e |- ( ph -> P e. CC ) $.
  rmlinzero.5 $e |- ( ph -> X e. RR ) $.
  rmlinzero.6 $e |- ( ph -> Y e. RR ) $.
  rmlinzero.7 $e |- ( ph -> R e. RR+ ) $.
  rmlinzero.8 $e |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( X [,] ( X + R ) ) /\
    ( Im ` z ) e. ( Y [,] ( Y + R ) ) ) } C_ A ) $.
  $( Affine functions integrate to zero around a square. Pair the parallel
    edges, integrating only constants. $)
  rmlinzero $p |- ( ph -> ( ( S. ( X [,] ( X + R ) ) ( ( k e. A |-> ( B + ( D
    x. ( k - P ) ) ) ) ` ( t + ( _i x. Y ) ) ) _d t - S. ( X [,] ( X + R ) ) (
    ( k e. A |-> ( B + ( D x. ( k - P ) ) ) ) ` ( t + ( _i x. ( Y + R ) ) ) )
    _d t ) + ( _i x. ( S. ( Y [,] ( Y + R ) ) ( ( k e. A |-> ( B + ( D x. ( k
    - P ) ) ) ) ` ( ( X + R ) + ( _i x. t ) ) ) _d t - S. ( Y [,] ( Y + R ) )
    ( ( k e. A |-> ( B + ( D x. ( k - P ) ) ) ) ` ( X + ( _i x. t ) ) ) _d t )
    ) ) = 0 ) $=
    wph vt cX cX cR caddc co cicc co vt cv ci cY cmul co caddc co vk cA cB cD
      vk cv cP cmin co cmul co caddc co cmpt cfv citg vt cX cX cR caddc co
      cicc co vt cv ci cY cR caddc co cmul co caddc co vk cA cB cD vk cv cP
      cmin co cmul co caddc co cmpt cfv citg cmin co ci vt cY cY cR caddc co
      cicc co cX cR caddc co ci vt cv cmul co caddc co vk cA cB cD vk cv cP
      cmin co cmul co caddc co cmpt cfv citg vt cY cY cR caddc co cicc co cX
      ci vt cv cmul co caddc co vk cA cB cD vk cv cP cmin co cmul co caddc co
      cmpt cfv citg cmin co cmul co caddc co vt cX cX cR caddc co cicc co vt
      cv ci cY cmul co caddc co vk cA cB cD vk cv cP cmin co cmul co caddc co
      cmpt cfv citg vt cX cX cR caddc co cicc co vt cv ci cY cR caddc co cmul
      co caddc co vk cA cB cD vk cv cP cmin co cmul co caddc co cmpt cfv citg
      cmin co vt cX cX cR caddc co cicc co vt cv ci cY cmul co caddc co vk cA
      cB cD vk cv cP cmin co cmul co caddc co cmpt cfv citg vt cX cX cR caddc
      co cicc co vt cv ci cY cR caddc co cmul co caddc co vk cA cB cD vk cv cP
      cmin co cmul co caddc co cmpt cfv citg cmin co cneg caddc co cc0 wph ci
      vt cY cY cR caddc co cicc co cX cR caddc co ci vt cv cmul co caddc co vk
      cA cB cD vk cv cP cmin co cmul co caddc co cmpt cfv citg vt cY cY cR
      caddc co cicc co cX ci vt cv cmul co caddc co vk cA cB cD vk cv cP cmin
      co cmul co caddc co cmpt cfv citg cmin co cmul co vt cX cX cR caddc co
      cicc co vt cv ci cY cmul co caddc co vk cA cB cD vk cv cP cmin co cmul
      co caddc co cmpt cfv citg vt cX cX cR caddc co cicc co vt cv ci cY cR
      caddc co cmul co caddc co vk cA cB cD vk cv cP cmin co cmul co caddc co
      cmpt cfv citg cmin co cneg vt cX cX cR caddc co cicc co vt cv ci cY cmul
      co caddc co vk cA cB cD vk cv cP cmin co cmul co caddc co cmpt cfv citg
      vt cX cX cR caddc co cicc co vt cv ci cY cR caddc co cmul co caddc co vk
      cA cB cD vk cv cP cmin co cmul co caddc co cmpt cfv citg cmin co caddc
      wph vt cX cX cR caddc co cicc co vt cv ci cY cmul co caddc co vk cA cB
      cD vk cv cP cmin co cmul co caddc co cmpt cfv citg vt cX cX cR caddc co
      cicc co vt cv ci cY cR caddc co cmul co caddc co vk cA cB cD vk cv cP
      cmin co cmul co caddc co cmpt cfv citg cmin co cneg ci vt cY cY cR caddc
      co cicc co cX cR caddc co ci vt cv cmul co caddc co vk cA cB cD vk cv cP
      cmin co cmul co caddc co cmpt cfv citg vt cY cY cR caddc co cicc co cX
      ci vt cv cmul co caddc co vk cA cB cD vk cv cP cmin co cmul co caddc co
      cmpt cfv citg cmin co cmul co wph vt cX cX cR caddc co cicc co vt cv ci
      cY cmul co caddc co vk cA cB cD vk cv cP cmin co cmul co caddc co cmpt
      cfv citg vt cX cX cR caddc co cicc co vt cv ci cY cR caddc co cmul co
      caddc co vk cA cB cD vk cv cP cmin co cmul co caddc co cmpt cfv citg
      cmin co cneg vt cX cX cR caddc co cicc co vt cv ci cY cR caddc co cmul
      co caddc co vk cA cB cD vk cv cP cmin co cmul co caddc co cmpt cfv citg
      vt cX cX cR caddc co cicc co vt cv ci cY cmul co caddc co vk cA cB cD vk
      cv cP cmin co cmul co caddc co cmpt cfv citg cmin co ci vt cY cY cR
      caddc co cicc co cX cR caddc co ci vt cv cmul co caddc co vk cA cB cD vk
      cv cP cmin co cmul co caddc co cmpt cfv citg vt cY cY cR caddc co cicc
      co cX ci vt cv cmul co caddc co vk cA cB cD vk cv cP cmin co cmul co
      caddc co cmpt cfv citg cmin co cmul co wph vt cX cX cR caddc co cicc co
      vt cv ci cY cmul co caddc co vk cA cB cD vk cv cP cmin co cmul co caddc
      co cmpt cfv citg vt cX cX cR caddc co cicc co vt cv ci cY cR caddc co
      cmul co caddc co vk cA cB cD vk cv cP cmin co cmul co caddc co cmpt cfv
      citg wph vz vt cA cR vk cA cB cD vk cv cP cmin co cmul co caddc co cmpt
      cX cY rmlinzero.5 rmlinzero.6 rmlinzero.7 wph cA cB cD cP vk rmlinzero.1
      rmlinzero.2 rmlinzero.3 rmlinzero.4 rmlinearc rmlinzero.8 rmexint1 wph
      vz vt cA cR vk cA cB cD vk cv cP cmin co cmul co caddc co cmpt cX cY
      rmlinzero.5 rmlinzero.6 rmlinzero.7 wph cA cB cD cP vk rmlinzero.1
      rmlinzero.2 rmlinzero.3 rmlinzero.4 rmlinearc rmlinzero.8 rmexint2
      negsubdi2d wph vt cX cX cR caddc co cicc co vt cv ci cY cR caddc co cmul
      co caddc co vk cA cB cD vk cv cP cmin co cmul co caddc co cmpt cfv citg
      vt cX cX cR caddc co cicc co vt cv ci cY cmul co caddc co vk cA cB cD vk
      cv cP cmin co cmul co caddc co cmpt cfv citg cmin co ci cD cR cmul co cR
      cmul co cmul co ci vt cY cY cR caddc co cicc co cX cR caddc co ci vt cv
      cmul co caddc co vk cA cB cD vk cv cP cmin co cmul co caddc co cmpt cfv
      citg vt cY cY cR caddc co cicc co cX ci vt cv cmul co caddc co vk cA cB
      cD vk cv cP cmin co cmul co caddc co cmpt cfv citg cmin co cmul co wph
      vt cX cX cR caddc co cicc co vt cv ci cY cR caddc co cmul co caddc co vk
      cA cB cD vk cv cP cmin co cmul co caddc co cmpt cfv citg vt cX cX cR
      caddc co cicc co vt cv ci cY cmul co caddc co vk cA cB cD vk cv cP cmin
      co cmul co caddc co cmpt cfv citg cmin co ci cD cR cmul co cmul co cR
      cmul co ci cD cR cmul co cR cmul co cmul co wph vt cX cX cR caddc co
      cicc co vt cv ci cY cR caddc co cmul co caddc co vk cA cB cD vk cv cP
      cmin co cmul co caddc co cmpt cfv citg vt cX cX cR caddc co cicc co vt
      cv ci cY cmul co caddc co vk cA cB cD vk cv cP cmin co cmul co caddc co
      cmpt cfv citg cmin co cD ci cR cmul co cmul co cR cmul co ci cD cR cmul
      co cmul co cR cmul co wph vz vt cA cB cD cP cR vk cX cY rmlinzero.1
      rmlinzero.2 rmlinzero.3 rmlinzero.4 rmlinzero.5 rmlinzero.6 rmlinzero.7
      rmlinzero.8 rmlinh wph cD ci cR cmul co cmul co ci cD cR cmul co cmul co
      cR cmul wph cD ci cR rmlinzero.3 ci cc wcel wph axicn a1i wph cR
      rmlinzero.7 rpcnd mul12d oveq1d eqtrd wph ci cD cR cmul co cR ci cc wcel
      wph axicn a1i wph cD cR rmlinzero.3 wph cR rmlinzero.7 rpcnd mulcld wph
      cR rmlinzero.7 rpcnd mulassd eqtrd wph ci vt cY cY cR caddc co cicc co
      cX cR caddc co ci vt cv cmul co caddc co vk cA cB cD vk cv cP cmin co
      cmul co caddc co cmpt cfv citg vt cY cY cR caddc co cicc co cX ci vt cv
      cmul co caddc co vk cA cB cD vk cv cP cmin co cmul co caddc co cmpt cfv
      citg cmin co cmul co ci cD cR cmul co cR cmul co cmul co wph vt cY cY cR
      caddc co cicc co cX cR caddc co ci vt cv cmul co caddc co vk cA cB cD vk
      cv cP cmin co cmul co caddc co cmpt cfv citg vt cY cY cR caddc co cicc
      co cX ci vt cv cmul co caddc co vk cA cB cD vk cv cP cmin co cmul co
      caddc co cmpt cfv citg cmin co cD cR cmul co cR cmul co ci cmul wph vz
      vt cA cB cD cP cR vk cX cY rmlinzero.1 rmlinzero.2 rmlinzero.3
      rmlinzero.4 rmlinzero.5 rmlinzero.6 rmlinzero.7 rmlinzero.8 rmlinvv
      oveq2d eqcomd eqtrd eqtrd eqcomd oveq2d wph vt cX cX cR caddc co cicc co
      vt cv ci cY cmul co caddc co vk cA cB cD vk cv cP cmin co cmul co caddc
      co cmpt cfv citg vt cX cX cR caddc co cicc co vt cv ci cY cR caddc co
      cmul co caddc co vk cA cB cD vk cv cP cmin co cmul co caddc co cmpt cfv
      citg cmin co wph vt cX cX cR caddc co cicc co vt cv ci cY cmul co caddc
      co vk cA cB cD vk cv cP cmin co cmul co caddc co cmpt cfv citg vt cX cX
      cR caddc co cicc co vt cv ci cY cR caddc co cmul co caddc co vk cA cB cD
      vk cv cP cmin co cmul co caddc co cmpt cfv citg wph vz vt cA cR vk cA cB
      cD vk cv cP cmin co cmul co caddc co cmpt cX cY rmlinzero.5 rmlinzero.6
      rmlinzero.7 wph cA cB cD cP vk rmlinzero.1 rmlinzero.2 rmlinzero.3
      rmlinzero.4 rmlinearc rmlinzero.8 rmexint1 wph vz vt cA cR vk cA cB cD
      vk cv cP cmin co cmul co caddc co cmpt cX cY rmlinzero.5 rmlinzero.6
      rmlinzero.7 wph cA cB cD cP vk rmlinzero.1 rmlinzero.2 rmlinzero.3
      rmlinzero.4 rmlinearc rmlinzero.8 rmexint2 subcld negidd eqtrd $.
$}

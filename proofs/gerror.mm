${
  rmangg.1 $e |- ( ph -> X e. RR ) $.
  rmangg.2 $e |- ( ph -> T e. RR+ ) $.
  rmangg.3 $e |- ( ph -> R e. RR+ ) $.
  rmangg.4 $e |- ( ph -> X < ( ( T / 4 ) / 2 ) ) $.
  rmangg.5 $e |- ( ph -> Y e. CC ) $.
  rmangg.6 $e |- ( ph -> ( abs ` Y ) <_ ( 2 x. R ) ) $.
  $( A difference quotient error below one eighth of the tolerance times a
    diameter at most twice the side gives a quarter of the tolerance times the
    side. $)
  rmangg $p |- ( ph -> ( X x. ( abs ` Y ) ) <_ ( ( T / 4 ) x. R ) ) $=
    wph cX cY cabs cfv cmul co cT c4 cdiv co c2 cdiv co c2 cR cmul co cmul co
      cT c4 cdiv co cR cmul co cle wph cX cY cabs cfv cmul co cT c4 cdiv co c2
      cdiv co cY cabs cfv cmul co cT c4 cdiv co c2 cdiv co c2 cR cmul co cmul
      co wph cX cY cabs cfv rmangg.1 wph cY rmangg.5 abscld remulcld wph cT c4
      cdiv co c2 cdiv co cY cabs cfv wph cT c4 cdiv co c2 cdiv co wph cT c4
      cdiv co c2 wph cT c4 rmangg.2 c4 crp wcel wph 4rp a1i rpdivcld c2 crp
      wcel wph 2rp a1i rpdivcld rpred wph cY rmangg.5 abscld remulcld wph cT
      c4 cdiv co c2 cdiv co c2 cR cmul co wph cT c4 cdiv co c2 cdiv co wph cT
      c4 cdiv co c2 wph cT c4 rmangg.2 c4 crp wcel wph 4rp a1i rpdivcld c2 crp
      wcel wph 2rp a1i rpdivcld rpred wph c2 cR cmul co wph c2 cR c2 crp wcel
      wph 2rp a1i rmangg.3 rpmulcld rpred remulcld wph cX cT c4 cdiv co c2
      cdiv co cY cabs cfv rmangg.1 wph cT c4 cdiv co c2 cdiv co wph cT c4 cdiv
      co c2 wph cT c4 rmangg.2 c4 crp wcel wph 4rp a1i rpdivcld c2 crp wcel
      wph 2rp a1i rpdivcld rpred wph cY rmangg.5 abscld wph cY rmangg.5
      absge0d wph cX cT c4 cdiv co c2 cdiv co rmangg.1 wph cT c4 cdiv co c2
      cdiv co wph cT c4 cdiv co c2 wph cT c4 rmangg.2 c4 crp wcel wph 4rp a1i
      rpdivcld c2 crp wcel wph 2rp a1i rpdivcld rpred rmangg.4 ltled lemul1ad
      wph cY cabs cfv c2 cR cmul co cT c4 cdiv co c2 cdiv co wph cY rmangg.5
      abscld wph c2 cR cmul co wph c2 cR c2 crp wcel wph 2rp a1i rmangg.3
      rpmulcld rpred wph cT c4 cdiv co c2 cdiv co wph cT c4 cdiv co c2 wph cT
      c4 rmangg.2 c4 crp wcel wph 4rp a1i rpdivcld c2 crp wcel wph 2rp a1i
      rpdivcld rpred wph cT c4 cdiv co c2 cdiv co wph cT c4 cdiv co c2 wph cT
      c4 rmangg.2 c4 crp wcel wph 4rp a1i rpdivcld c2 crp wcel wph 2rp a1i
      rpdivcld rpge0d rmangg.6 lemul2ad letrd wph cT c4 cdiv co c2 cdiv co c2
      cmul co cR cmul co cT c4 cdiv co c2 cdiv co c2 cR cmul co cmul co cT c4
      cdiv co cR cmul co wph cT c4 cdiv co c2 cdiv co c2 cR wph cT c4 cdiv co
      c2 cdiv co wph cT c4 cdiv co c2 wph cT c4 rmangg.2 c4 crp wcel wph 4rp
      a1i rpdivcld c2 crp wcel wph 2rp a1i rpdivcld rpcnd wph 2cnd wph cR
      rmangg.3 rpcnd mulassd wph cT c4 cdiv co c2 cdiv co c2 cmul co cT c4
      cdiv co cR cmul wph cT c4 cdiv co c2 wph cT c4 cdiv co wph cT c4
      rmangg.2 c4 crp wcel wph 4rp a1i rpdivcld rpcnd wph 2cnd c2 cc0 wne wph
      2ne0 a1i divcan1d oveq1d eqtr3d breqtrd $.
$}

${
  rmangfact.1 $e |- ( ph -> A e. CC ) $.
  rmangfact.2 $e |- ( ph -> B e. CC ) $.
  rmangfact.3 $e |- ( ph -> C e. CC ) $.
  rmangfact.4 $e |- ( ph -> D e. CC ) $.
  rmangfact.5 $e |- ( ph -> D =/= 0 ) $.
  $( Factor the error of linear approximation as the secant error times the
    displacement. $)
  rmangfact $p |- ( ph -> ( abs ` ( A - ( B + ( C x. D ) ) ) ) = ( ( abs ` ( (
    ( A - B ) / D ) - C ) ) x. ( abs ` D ) ) ) $=
    wph cA cB cmin co cD cdiv co cC cmin co cD cmul co cabs cfv cA cB cC cD
      cmul co caddc co cmin co cabs cfv cA cB cmin co cD cdiv co cC cmin co
      cabs cfv cD cabs cfv cmul co wph cA cB cmin co cD cdiv co cC cmin co cD
      cmul co cA cB cC cD cmul co caddc co cmin co cabs wph cA cB cmin co cD
      cdiv co cC cmin co cD cmul co cA cB cmin co cD cdiv co cD cmul co cC cD
      cmul co cmin co cA cB cmin co cC cD cmul co cmin co cA cB cC cD cmul co
      caddc co cmin co wph cA cB cmin co cD cdiv co cC cD wph cA cB cmin co cD
      wph cA cB rmangfact.1 rmangfact.2 subcld rmangfact.4 rmangfact.5 divcld
      rmangfact.3 rmangfact.4 subdird wph cA cB cmin co cD cdiv co cD cmul co
      cA cB cmin co cC cD cmul co cmin wph cA cB cmin co cD wph cA cB
      rmangfact.1 rmangfact.2 subcld rmangfact.4 rmangfact.5 divcan1d oveq1d
      wph cA cB cC cD cmul co rmangfact.1 rmangfact.2 wph cC cD rmangfact.3
      rmangfact.4 mulcld subsub4d 3eqtrd fveq2d wph cA cB cmin co cD cdiv co
      cC cmin co cD wph cA cB cmin co cD cdiv co cC wph cA cB cmin co cD wph
      cA cB rmangfact.1 rmangfact.2 subcld rmangfact.4 rmangfact.5 divcld
      rmangfact.3 subcld rmangfact.4 absmuld eqtr3d $.
$}

${
  rmangrad.1 $e |- ( ph -> T e. RR+ ) $.
  rmangrad.2 $e |- ( ph -> R e. RR+ ) $.
  rmangrad.3 $e |- ( ph -> D e. RR+ ) $.
  rmangrad.4 $e |- ( ph -> X e. CC ) $.
  rmangrad.5 $e |- ( ph -> ( abs ` X ) <_ ( 2 x. R ) ) $.
  rmangrad.r $e |- ( ph -> R < ( D / 2 ) ) $.
  $( Taking the side smaller than half the neighborhood radius absorbs the
    square diameter. $)
  rmangrad $p |- ( ph -> ( abs ` X ) < D ) $=
    wph cX cabs cfv c2 cR cmul co cD wph cX rmangrad.4 abscld wph c2 cR cmul
      co wph c2 cR c2 crp wcel wph 2rp a1i rmangrad.2 rpmulcld rpred wph cD
      rmangrad.3 rpred rmangrad.5 wph c2 cR cmul co cD clt wbr cR cD c2 cdiv
      co clt wbr rmangrad.r wph cR cD c2 wph cR rmangrad.2 rpred wph cD
      rmangrad.3 rpred c2 crp wcel wph 2rp a1i ltmuldiv2d mpbird lelttrd $.
$}

${
  rmangerr0.1 $e |- ( ph -> ( F ` P ) e. CC ) $.
  rmangerr0.2 $e |- ( ph -> ( ( CC _D F ) ` P ) e. CC ) $.
  rmangerr0.3 $e |- ( ph -> T e. RR+ ) $.
  rmangerr0.4 $e |- ( ph -> R e. RR+ ) $.
  rmangerr0.p $e |- ( ph -> P e. CC ) $.
  $( At the center the linear approximation is exact. $)
  rmangerr0 $p |- ( ph -> ( abs ` ( ( F ` P ) - ( ( F ` P ) + ( ( ( CC _D F )
    ` P ) x. ( P - P ) ) ) ) ) <_ ( ( T / 4 ) x. R ) ) $=
    wph cP cF cfv cP cF cfv cP cc cF cdv co cfv cP cP cmin co cmul co caddc co
      cmin co cabs cfv cc0 cT c4 cdiv co cR cmul co cle wph cP cF cfv cP cF
      cfv cP cc cF cdv co cfv cP cP cmin co cmul co caddc co cmin co cabs cfv
      cc0 cabs cfv cc0 wph cP cF cfv cP cF cfv cP cc cF cdv co cfv cP cP cmin
      co cmul co caddc co cmin co cc0 cabs wph cP cF cfv cP cF cfv cP cc cF
      cdv co cfv cP cP cmin co cmul co caddc co cmin co cP cF cfv cP cF cfv
      cmin co cc0 wph cP cF cfv cP cc cF cdv co cfv cP cP cmin co cmul co
      caddc co cP cF cfv cP cF cfv cmin wph cP cF cfv cP cc cF cdv co cfv cP
      cP cmin co cmul co caddc co cP cF cfv cc0 caddc co cP cF cfv wph cP cc
      cF cdv co cfv cP cP cmin co cmul co cc0 cP cF cfv caddc wph cP cc cF cdv
      co cfv cP cP cmin co cmul co cP cc cF cdv co cfv cc0 cmul co cc0 wph cP
      cP cmin co cc0 cP cc cF cdv co cfv cmul wph cP rmangerr0.p subidd oveq2d
      wph cP cc cF cdv co cfv rmangerr0.2 mul01d eqtrd oveq2d wph cP cF cfv
      rmangerr0.1 addridd eqtrd oveq2d wph cP cF cfv rmangerr0.1 subidd eqtrd
      fveq2d abs0 eqtrdi wph cT c4 cdiv co cR cmul co wph cT c4 cdiv co cR wph
      cT c4 rmangerr0.3 c4 crp wcel wph 4rp a1i rpdivcld rmangerr0.4 rpmulcld
      rpge0d eqbrtrd $.
$}

${
  $d w u $.
  $d w A $.
  $d w F $.
  $d w P $.
  $d w X $.
  $d w T $.
  $d w D $.
  $d u A $.
  $d u F $.
  $d u P $.
  $d u X $.
  $d u T $.
  $d u D $.
  rmangerrn.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmangerrn.2 $e |- ( ph -> F : A --> CC ) $.
  rmangerrn.3 $e |- ( ph -> A C_ dom ( CC _D F ) ) $.
  rmangerrn.4 $e |- ( ph -> P e. A ) $.
  rmangerrn.5 $e |- ( ph -> T e. RR+ ) $.
  rmangerrn.6 $e |- ( ph -> R e. RR+ ) $.
  rmangerrn.7 $e |- ( ph -> D e. RR+ ) $.
  rmangerrn.8 $e |- ( ph -> A. u e. ( A \ { P } ) ( ( u =/= P /\ ( abs ` ( u -
    P ) ) < D ) -> ( abs ` ( ( ( w e. ( A \ { P } ) |-> ( ( ( F ` w ) - ( F `
    P ) ) / ( w - P ) ) ) ` u ) - ( ( CC _D F ) ` P ) ) ) < ( ( T / 4 ) / 2 )
    ) ) $.
  rmangerrn.9 $e |- ( ph -> X e. A ) $.
  rmangerrn.10 $e |- ( ph -> ( abs ` ( X - P ) ) <_ ( 2 x. R ) ) $.
  rmangerrn.11 $e |- ( ph -> R < ( D / 2 ) ) $.
  rmangerrn.12 $e |- ( ph -> X =/= P ) $.
  $( For a point distinct from the center, control of the secant error gives
    the required uniform linear approximation. $)
  rmangerrn $p |- ( ph -> ( abs ` ( ( F ` X ) - ( ( F ` P ) + ( ( ( CC _D F )
    ` P ) x. ( X - P ) ) ) ) ) <_ ( ( T / 4 ) x. R ) ) $=
    wph cX cF cfv cP cF cfv cP cc cF cdv co cfv cX cP cmin co cmul co caddc co
      cmin co cabs cfv cX cF cfv cP cF cfv cmin co cX cP cmin co cdiv co cP cc
      cF cdv co cfv cmin co cabs cfv cX cP cmin co cabs cfv cmul co cT c4 cdiv
      co cR cmul co cle wph cX cF cfv cP cF cfv cP cc cF cdv co cfv cX cP cmin
      co wph cA cc cX cF rmangerrn.2 rmangerrn.9 ffvelcdmd wph cA cc cP cF
      rmangerrn.2 rmangerrn.4 ffvelcdmd wph cA cP cF rmangerrn.1 rmangerrn.2
      rmangerrn.3 rmangerrn.4 rmangdc wph cX cP wph cA cc cX wph cA
      rmangerrn.1 rmanopss rmangerrn.9 sseldd wph cA cc cP wph cA rmangerrn.1
      rmanopss rmangerrn.4 sseldd subcld wph cX cP wph cA cc cX wph cA
      rmangerrn.1 rmanopss rmangerrn.9 sseldd wph cA cc cP wph cA rmangerrn.1
      rmanopss rmangerrn.4 sseldd rmangerrn.12 subne0d rmangfact wph cR cT cX
      cF cfv cP cF cfv cmin co cX cP cmin co cdiv co cP cc cF cdv co cfv cmin
      co cabs cfv cX cP cmin co wph cX cF cfv cP cF cfv cmin co cX cP cmin co
      cdiv co cP cc cF cdv co cfv cmin co wph cX cF cfv cP cF cfv cmin co cX
      cP cmin co cdiv co cP cc cF cdv co cfv wph cX cF cfv cP cF cfv cmin co
      cX cP cmin co wph cX cF cfv cP cF cfv wph cA cc cX cF rmangerrn.2
      rmangerrn.9 ffvelcdmd wph cA cc cP cF rmangerrn.2 rmangerrn.4 ffvelcdmd
      subcld wph cX cP wph cA cc cX wph cA rmangerrn.1 rmanopss rmangerrn.9
      sseldd wph cA cc cP wph cA rmangerrn.1 rmanopss rmangerrn.4 sseldd
      subcld wph cX cP wph cA cc cX wph cA rmangerrn.1 rmanopss rmangerrn.9
      sseldd wph cA cc cP wph cA rmangerrn.1 rmanopss rmangerrn.4 sseldd
      rmangerrn.12 subne0d divcld wph cA cP cF rmangerrn.1 rmangerrn.2
      rmangerrn.3 rmangerrn.4 rmangdc subcld abscld rmangerrn.5 rmangerrn.6
      wph vw vu cA cD cP cT c4 cdiv co c2 cdiv co cF cX rmangerrn.1
      rmangerrn.2 rmangerrn.3 rmangerrn.4 wph cT c4 cdiv co c2 wph cT c4
      rmangerrn.5 c4 crp wcel wph 4rp a1i rpdivcld c2 crp wcel wph 2rp a1i
      rpdivcld rmangerrn.8 rmangerrn.9 rmangerrn.12 wph cD cR cT cX cP cmin co
      rmangerrn.5 rmangerrn.6 rmangerrn.7 wph cX cP wph cA cc cX wph cA
      rmangerrn.1 rmanopss rmangerrn.9 sseldd wph cA cc cP wph cA rmangerrn.1
      rmanopss rmangerrn.4 sseldd subcld rmangerrn.10 rmangerrn.11 rmangrad
      rmangerr wph cX cP wph cA cc cX wph cA rmangerrn.1 rmanopss rmangerrn.9
      sseldd wph cA cc cP wph cA rmangerrn.1 rmanopss rmangerrn.4 sseldd
      subcld rmangerrn.10 rmangg eqbrtrd $.
$}

${
  $d w u $.
  $d w A $.
  $d w F $.
  $d w P $.
  $d w X $.
  $d w T $.
  $d w D $.
  $d u A $.
  $d u F $.
  $d u P $.
  $d u X $.
  $d u T $.
  $d u D $.
  rmangerrall.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmangerrall.2 $e |- ( ph -> F : A --> CC ) $.
  rmangerrall.3 $e |- ( ph -> A C_ dom ( CC _D F ) ) $.
  rmangerrall.4 $e |- ( ph -> P e. A ) $.
  rmangerrall.5 $e |- ( ph -> T e. RR+ ) $.
  rmangerrall.6 $e |- ( ph -> R e. RR+ ) $.
  rmangerrall.7 $e |- ( ph -> D e. RR+ ) $.
  rmangerrall.8 $e |- ( ph -> A. u e. ( A \ { P } ) ( ( u =/= P /\ ( abs ` ( u
    - P ) ) < D ) -> ( abs ` ( ( ( w e. ( A \ { P } ) |-> ( ( ( F ` w ) - ( F
    ` P ) ) / ( w - P ) ) ) ` u ) - ( ( CC _D F ) ` P ) ) ) < ( ( T / 4 ) / 2
    ) ) ) $.
  rmangerrall.9 $e |- ( ph -> X e. A ) $.
  rmangerrall.10 $e |- ( ph -> ( abs ` ( X - P ) ) <_ ( 2 x. R ) ) $.
  rmangerrall.11 $e |- ( ph -> R < ( D / 2 ) ) $.
  $( The linear approximation estimate also holds if the point coincides with
    the center. $)
  rmangerrall $p |- ( ph -> ( abs ` ( ( F ` X ) - ( ( F ` P ) + ( ( ( CC _D F
    ) ` P ) x. ( X - P ) ) ) ) ) <_ ( ( T / 4 ) x. R ) ) $=
    wph cX cF cfv cP cF cfv cP cc cF cdv co cfv cX cP cmin co cmul co caddc co
      cmin co cabs cfv cT c4 cdiv co cR cmul co cle wbr cP cF cfv cP cF cfv cP
      cc cF cdv co cfv cP cP cmin co cmul co caddc co cmin co cabs cfv cT c4
      cdiv co cR cmul co cle wbr cX cP cX cP wceq cX cF cfv cP cF cfv cP cc cF
      cdv co cfv cX cP cmin co cmul co caddc co cmin co cabs cfv cP cF cfv cP
      cF cfv cP cc cF cdv co cfv cP cP cmin co cmul co caddc co cmin co cabs
      cfv cT c4 cdiv co cR cmul co cle cX cP wceq cX cF cfv cP cF cfv cP cc cF
      cdv co cfv cX cP cmin co cmul co caddc co cmin co cP cF cfv cP cF cfv cP
      cc cF cdv co cfv cP cP cmin co cmul co caddc co cmin co cabs cX cP wceq
      cX cF cfv cP cF cfv cP cF cfv cP cc cF cdv co cfv cX cP cmin co cmul co
      caddc co cP cF cfv cP cc cF cdv co cfv cP cP cmin co cmul co caddc co
      cmin cX cP cF fveq2 cX cP wceq cP cc cF cdv co cfv cX cP cmin co cmul co
      cP cc cF cdv co cfv cP cP cmin co cmul co cP cF cfv caddc cX cP wceq cX
      cP cmin co cP cP cmin co cP cc cF cdv co cfv cmul cX cP cP cmin oveq1
      oveq2d oveq2d oveq12d fveq2d breq1d wph cX cP wne wa vw vu cA cD cP cR
      cT cF cX wph cA ccnfld ctopn cfv wcel cX cP wne rmangerrall.1 adantr wph
      cA cc cF wf cX cP wne rmangerrall.2 adantr wph cA cc cF cdv co cdm wss
      cX cP wne rmangerrall.3 adantr wph cP cA wcel cX cP wne rmangerrall.4
      adantr wph cT crp wcel cX cP wne rmangerrall.5 adantr wph cR crp wcel cX
      cP wne rmangerrall.6 adantr wph cD crp wcel cX cP wne rmangerrall.7
      adantr wph vu cv cP wne vu cv cP cmin co cabs cfv cD clt wbr wa vu cv vw
      cA cP csn cdif vw cv cF cfv cP cF cfv cmin co vw cv cP cmin co cdiv co
      cmpt cfv cP cc cF cdv co cfv cmin co cabs cfv cT c4 cdiv co c2 cdiv co
      clt wbr wi vu cA cP csn cdif wral cX cP wne rmangerrall.8 adantr wph cX
      cA wcel cX cP wne rmangerrall.9 adantr wph cX cP cmin co cabs cfv c2 cR
      cmul co cle wbr cX cP wne rmangerrall.10 adantr wph cR cD c2 cdiv co clt
      wbr cX cP wne rmangerrall.11 adantr wph cX cP wne simpr rmangerrn wph cP
      cR cT cF wph cA cc cP cF rmangerrall.2 rmangerrall.4 ffvelcdmd wph cA cP
      cF rmangerrall.1 rmangerrall.2 rmangerrall.3 rmangerrall.4 rmangdc
      rmangerrall.5 rmangerrall.6 wph cA cc cP wph cA rmangerrall.1 rmanopss
      rmangerrall.4 sseldd rmangerr0 pm2.61ne $.
$}

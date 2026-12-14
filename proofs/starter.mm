${
  $d y ph $.
  $d y A $.
  $d y P $.
  rmrtshift.o $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmrtshift.p $e |- ( ph -> P e. CC ) $.
  $( The translation by the negative of an omitted point has derivative one.
    $)
  rmrtshiftd $p |- ( ph -> ( CC _D ( y e. A |-> ( y - P ) ) ) = ( y e. A |-> 1
    ) ) $=
    wph cc vy cA vy cv cP cmin co cmpt cdv co vy cA c1 cc0 cmin co cmpt vy cA
      c1 cmpt wph vy vy cv c1 cP cc0 cc cc cc cA cc cr cc cpr wcel wph
      cnelprrecn a1i wph cA cc vy cv wph cA ccnfld ctopn cfv cuni cc wph cA
      ccnfld ctopn cfv wcel cA ccnfld ctopn cfv cuni wss rmrtshift.o cA ccnfld
      ctopn cfv elssuni syl unicntop sseqtrrdi sselda wph vy cv cA wcel wa
      1cnd wph vy cA cc cc cr cc cpr wcel wph cnelprrecn a1i wph cA ccnfld
      ctopn cfv ccnfld ctopn cfv cc crest co rmrtshift.o ccnfld ctopn cfv cc
      ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtopon toponrestid eleqtrdi
      dvmptidg wph cP cc wcel vy cv cA wcel rmrtshift.p adantr wph vy cv cA
      wcel wa 0cnd wph vy cA cP cc cc cr cc cpr wcel wph cnelprrecn a1i wph cA
      ccnfld ctopn cfv ccnfld ctopn cfv cc crest co rmrtshift.o ccnfld ctopn
      cfv cc ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtopon toponrestid
      eleqtrdi rmrtshift.p dvmptconst dvmptsub wph vy cA c1 cc0 cmin co c1 wph
      c1 wph 1cnd subid1d mpteq2dv eqtrd $.
  $( The translated coordinate is holomorphic on the open set. $)
  rmrtshifth $p |- ( ph -> A C_ dom ( CC _D ( y e. A |-> ( y - P ) ) ) ) $=
    wph cA cA cc vy cA vy cv cP cmin co cmpt cdv co cdm cA ssid wph cc vy cA
      vy cv cP cmin co cmpt cdv co cdm vy cA c1 cmpt cdm cA wph cc vy cA vy cv
      cP cmin co cmpt cdv co vy cA c1 cmpt wph vy cA cP rmrtshift.o
      rmrtshift.p rmrtshiftd dmeqd vy cA c1 vy cA c1 cmpt 1ex vy cA c1 cmpt
      eqid dmmpti eqtrdi sseqtrrid $.
  rmrtshift.n $e |- ( ph -> -. P e. A ) $.
  $( An omitted point makes the translated coordinate nonzero. $)
  rmrtshiftf $p |- ( ph -> ( y e. A |-> ( y - P ) ) : A --> ( CC \ { 0 } ) )
    $=
    wph vy cA vy cv cP cmin co cc cc0 csn cdif wph vy cv cA wcel wa vy cv cP
      cmin co cc cc0 wph vy cv cA wcel wa vy cv cP wph cA cc vy cv wph cA
      ccnfld ctopn cfv cuni cc wph cA ccnfld ctopn cfv wcel cA ccnfld ctopn
      cfv cuni wss rmrtshift.o cA ccnfld ctopn cfv elssuni syl unicntop
      sseqtrrdi sselda wph cP cc wcel vy cv cA wcel rmrtshift.p adantr subcld
      wph vy cv cA wcel wa vy cv cP wph cA cc vy cv wph cA ccnfld ctopn cfv
      cuni cc wph cA ccnfld ctopn cfv wcel cA ccnfld ctopn cfv cuni wss
      rmrtshift.o cA ccnfld ctopn cfv elssuni syl unicntop sseqtrrdi sselda
      wph cP cc wcel vy cv cA wcel rmrtshift.p adantr wph vy cv cA wcel wa vy
      cv cA wcel cP cA wcel wn vy cv cP wne wph vy cv cA wcel simpr wph cP cA
      wcel wn vy cv cA wcel rmrtshift.n adantr vy cv cP cA nelne2 syl2anc
      subne0d eldifsnd fmpttd $.
  $( Zero is outside the range of the translation. $)
  rmrtshiftnz $p |- ( ph -> -. 0 e. ran ( y e. A |-> ( y - P ) ) ) $=
    wph vy cA vy cv cP cmin co cmpt crn cc wss cc0 vy cA vy cv cP cmin co cmpt
      crn wcel wn wph vy cA vy cv cP cmin co cmpt crn cc cc0 csn cdif wss vy
      cA vy cv cP cmin co cmpt crn cc wss cc0 vy cA vy cv cP cmin co cmpt crn
      wcel wn wa wph cA cc cc0 csn cdif vy cA vy cv cP cmin co cmpt wph vy cA
      cP rmrtshift.o rmrtshift.p rmrtshift.n rmrtshiftf frnd vy cA vy cv cP
      cmin co cmpt crn cc cc0 ssdifsn sylib simprd $.
  $( The translated coordinate is continuous on the source. $)
  rmrtshiftcn $p |- ( ph -> ( y e. A |-> ( y - P ) ) e. ( A -cn-> CC ) ) $=
    wph cA cc cc0 csn cdif vy cA vy cv cP cmin co cmpt wph vy cA cP
      rmrtshift.o rmrtshift.p rmrtshift.n rmrtshiftf wph vy cA cP rmrtshift.o
      rmrtshift.p rmrtshifth rmancn $.
$}

${
  $d y A $.
  $d y P $.
  $d y X $.
  $( Value of the translated coordinate. $)
  rmrtshiftval $p |- ( X e. A -> ( ( y e. A |-> ( y - P ) ) ` X ) = ( X - P )
    ) $=
    vy cX vy cv cP cmin co cX cP cmin co cA vy cA vy cv cP cmin co cmpt vy cv
      cX cP cmin oveq1 vy cA vy cv cP cmin co cmpt eqid cX cP cmin ovex fvmpt
      $.
$}

${
  $d x v h $.
  $d v ph $.
  $d v A $.
  $d v G $.
  $d h ph $.
  $d h A $.
  $d h G $.
  $d x ph $.
  $d x A $.
  $d x G $.
  rmrtrootup.o $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmrtrootup.f $e |- ( ph -> G : A --> ( CC \ { 0 } ) ) $.
  rmrtrootup.d $e |- ( ph -> A C_ dom ( CC _D G ) ) $.
  rmrtrootup.c $e |- ( ph -> E. h e. ( A -cn-> CC ) ( h : A --> ( CC \ { 0 } )
    /\ A. x e. A ( ( h ` x ) ^ 2 ) = ( G ` x ) ) ) $.
  $( The continuous lift of a nowhere vanishing holomorphic function through
    squaring is holomorphic. $)
  rmrtrootup $p |- ( ph -> E. h e. ( A -cn-> CC ) ( h : A --> ( CC \ { 0 } )
    /\ A C_ dom ( CC _D h ) /\ A. x e. A ( ( h ` x ) ^ 2 ) = ( G ` x ) ) ) $=
    wph cA cc cc0 csn cdif vh cv wf vx cv vh cv cfv c2 cexp co vx cv cG cfv
      wceq vx cA wral wa vh cA cc ccncf co wrex cA cc cc0 csn cdif vh cv wf cA
      cc vh cv cdv co cdm wss vx cv vh cv cfv c2 cexp co vx cv cG cfv wceq vx
      cA wral w3a vh cA cc ccncf co wrex rmrtrootup.c wph cA cc cc0 csn cdif
      vh cv wf vx cv vh cv cfv c2 cexp co vx cv cG cfv wceq vx cA wral wa cA
      cc cc0 csn cdif vh cv wf cA cc vh cv cdv co cdm wss vx cv vh cv cfv c2
      cexp co vx cv cG cfv wceq vx cA wral w3a vh cA cc ccncf co wph vh cv cA
      cc ccncf co wcel wa cA cc cc0 csn cdif vh cv wf vx cv vh cv cfv c2 cexp
      co vx cv cG cfv wceq vx cA wral wa cA cc cc0 csn cdif vh cv wf cA cc vh
      cv cdv co cdm wss vx cv vh cv cfv c2 cexp co vx cv cG cfv wceq vx cA
      wral w3a wph vh cv cA cc ccncf co wcel wa cA cc cc0 csn cdif vh cv wf vx
      cv vh cv cfv c2 cexp co vx cv cG cfv wceq vx cA wral wa wa cA cc cc0 csn
      cdif vh cv wf cA cc vh cv cdv co cdm wss vx cv vh cv cfv c2 cexp co vx
      cv cG cfv wceq vx cA wral wph vh cv cA cc ccncf co wcel wa cA cc cc0 csn
      cdif vh cv wf vx cv vh cv cfv c2 cexp co vx cv cG cfv wceq vx cA wral
      simprl wph vh cv cA cc ccncf co wcel wa cA cc cc0 csn cdif vh cv wf vx
      cv vh cv cfv c2 cexp co vx cv cG cfv wceq vx cA wral wa wa vv cA cG vh
      cv wph cA ccnfld ctopn cfv wcel vh cv cA cc ccncf co wcel cA cc cc0 csn
      cdif vh cv wf vx cv vh cv cfv c2 cexp co vx cv cG cfv wceq vx cA wral wa
      rmrtrootup.o ad2antrr wph vh cv cA cc ccncf co wcel cA cc cc0 csn cdif
      vh cv wf vx cv vh cv cfv c2 cexp co vx cv cG cfv wceq vx cA wral wa
      simplr wph vh cv cA cc ccncf co wcel wa cA cc cc0 csn cdif vh cv wf vx
      cv vh cv cfv c2 cexp co vx cv cG cfv wceq vx cA wral wa wa cA cc cc0 csn
      cdif cc cG wph cA cc cc0 csn cdif cG wf vh cv cA cc ccncf co wcel cA cc
      cc0 csn cdif vh cv wf vx cv vh cv cfv c2 cexp co vx cv cG cfv wceq vx cA
      wral wa rmrtrootup.f ad2antrr cc cc0 csn cdif cc wss wph vh cv cA cc
      ccncf co wcel wa cA cc cc0 csn cdif vh cv wf vx cv vh cv cfv c2 cexp co
      vx cv cG cfv wceq vx cA wral wa wa cc cc0 csn difss a1i fssd wph cA cc
      cG cdv co cdm wss vh cv cA cc ccncf co wcel cA cc cc0 csn cdif vh cv wf
      vx cv vh cv cfv c2 cexp co vx cv cG cfv wceq vx cA wral wa rmrtrootup.d
      ad2antrr wph vh cv cA cc ccncf co wcel wa cA cc cc0 csn cdif vh cv wf vx
      cv vh cv cfv c2 cexp co vx cv cG cfv wceq vx cA wral wa wa vv cv cA wcel
      wa vx cv vh cv cfv c2 cexp co vx cv cG cfv wceq vv cv vh cv cfv c2 cexp
      co vv cv cG cfv wceq vx cA vv cv vx cv vv cv wceq vx cv vh cv cfv c2
      cexp co vv cv vh cv cfv c2 cexp co vx cv cG cfv vv cv cG cfv vx cv vv cv
      wceq vx cv vh cv cfv vv cv vh cv cfv c2 cexp vx cv vv cv vh cv fveq2
      oveq1d vx cv vv cv cG fveq2 eqeq12d wph vh cv cA cc ccncf co wcel wa cA
      cc cc0 csn cdif vh cv wf vx cv vh cv cfv c2 cexp co vx cv cG cfv wceq vx
      cA wral wa wa vx cv vh cv cfv c2 cexp co vx cv cG cfv wceq vx cA wral vv
      cv cA wcel wph vh cv cA cc ccncf co wcel wa cA cc cc0 csn cdif vh cv wf
      vx cv vh cv cfv c2 cexp co vx cv cG cfv wceq vx cA wral simprr adantr
      wph vh cv cA cc ccncf co wcel wa cA cc cc0 csn cdif vh cv wf vx cv vh cv
      cfv c2 cexp co vx cv cG cfv wceq vx cA wral wa wa vv cv cA wcel simpr
      rspcdva wph vh cv cA cc ccncf co wcel wa cA cc cc0 csn cdif vh cv wf vx
      cv vh cv cfv c2 cexp co vx cv cG cfv wceq vx cA wral wa wa vv cv cA wcel
      wa vv cv cG cfv cc cc0 csn cdif wcel vv cv cG cfv cc0 wne wph vh cv cA
      cc ccncf co wcel wa cA cc cc0 csn cdif vh cv wf vx cv vh cv cfv c2 cexp
      co vx cv cG cfv wceq vx cA wral wa wa cA cc cc0 csn cdif vv cv cG wph cA
      cc cc0 csn cdif cG wf vh cv cA cc ccncf co wcel cA cc cc0 csn cdif vh cv
      wf vx cv vh cv cfv c2 cexp co vx cv cG cfv wceq vx cA wral wa
      rmrtrootup.f ad2antrr ffvelcdmda vv cv cG cfv cc cc0 eldifsni syl
      rmmbhol wph vh cv cA cc ccncf co wcel wa cA cc cc0 csn cdif vh cv wf vx
      cv vh cv cfv c2 cexp co vx cv cG cfv wceq vx cA wral simprr 3jca ex
      reximdva mpd $.
$}

${
  $d x y h z $.
  $d x ph $.
  $d x A $.
  $d x P $.
  $d x O $.
  $d y ph $.
  $d y A $.
  $d y P $.
  $d y O $.
  $d h ph $.
  $d h A $.
  $d h P $.
  $d h O $.
  $d z ph $.
  $d z A $.
  $d z P $.
  $d z O $.
  rmrtrootcov.o $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmrtrootcov.s $e |- ( ph -> ( ( TopOpen ` CCfld ) |`t A ) e. SConn ) $.
  rmrtrootcov.b $e |- ( ph -> O e. A ) $.
  rmrtrootcov.p $e |- ( ph -> P e. CC ) $.
  rmrtrootcov.n $e |- ( ph -> -. P e. A ) $.
  rmrtrootcov.c $e |- ( ph -> ( z e. ( CC \ { 0 } ) |-> ( z ^ 2 ) ) e. ( ( (
    TopOpen ` CCfld ) |`t ( CC \ { 0 } ) ) CovMap ( ( TopOpen ` CCfld ) |`t (
    CC \ { 0 } ) ) ) ) $.
  $( Lifting a translation by an omitted point yields a continuous and
    holomorphic square root on the source, assuming the covering property of
    squaring. $)
  rmrtrootcov $p |- ( ph -> E. h e. ( A -cn-> CC ) ( h : A --> CC /\ A C_ dom
    ( CC _D h ) /\ A. x e. A ( ( h ` x ) ^ 2 ) = ( x - P ) ) ) $=
    wph cA cc cc0 csn cdif vh cv wf cA cc vh cv cdv co cdm wss vx cv vh cv cfv
      c2 cexp co vx cv vy cA vy cv cP cmin co cmpt cfv wceq vx cA wral w3a vh
      cA cc ccncf co wrex cA cc vh cv wf cA cc vh cv cdv co cdm wss vx cv vh
      cv cfv c2 cexp co vx cv cP cmin co wceq vx cA wral w3a vh cA cc ccncf co
      wrex wph vx cA vh vy cA vy cv cP cmin co cmpt rmrtrootcov.o wph vy cA cP
      rmrtrootcov.o rmrtrootcov.p rmrtrootcov.n rmrtshiftf wph vy cA cP
      rmrtrootcov.o rmrtrootcov.p rmrtshifth wph vx vz cA vh vy cA vy cv cP
      cmin co cmpt cO rmrtrootcov.o rmrtrootcov.s rmrtrootcov.b wph vy cA cP
      rmrtrootcov.o rmrtrootcov.p rmrtrootcov.n rmrtshiftcn wph vy cA cP
      rmrtrootcov.o rmrtrootcov.p rmrtrootcov.n rmrtshiftnz rmrtrootcov.c
      rmexroot rmrtrootup wph cA cc cc0 csn cdif vh cv wf cA cc vh cv cdv co
      cdm wss vx cv vh cv cfv c2 cexp co vx cv vy cA vy cv cP cmin co cmpt cfv
      wceq vx cA wral w3a cA cc vh cv wf cA cc vh cv cdv co cdm wss vx cv vh
      cv cfv c2 cexp co vx cv cP cmin co wceq vx cA wral w3a vh cA cc ccncf co
      wph vh cv cA cc ccncf co wcel wa cA cc cc0 csn cdif vh cv wf cA cc vh cv
      cdv co cdm wss vx cv vh cv cfv c2 cexp co vx cv vy cA vy cv cP cmin co
      cmpt cfv wceq vx cA wral w3a cA cc vh cv wf cA cc vh cv cdv co cdm wss
      vx cv vh cv cfv c2 cexp co vx cv cP cmin co wceq vx cA wral w3a wph vh
      cv cA cc ccncf co wcel wa cA cc cc0 csn cdif vh cv wf cA cc vh cv cdv co
      cdm wss vx cv vh cv cfv c2 cexp co vx cv vy cA vy cv cP cmin co cmpt cfv
      wceq vx cA wral w3a wa cA cc vh cv wf cA cc vh cv cdv co cdm wss vx cv
      vh cv cfv c2 cexp co vx cv cP cmin co wceq vx cA wral wph vh cv cA cc
      ccncf co wcel wa cA cc cc0 csn cdif vh cv wf cA cc vh cv cdv co cdm wss
      vx cv vh cv cfv c2 cexp co vx cv vy cA vy cv cP cmin co cmpt cfv wceq vx
      cA wral w3a wa vh cv cA cc ccncf co wcel cA cc vh cv wf wph vh cv cA cc
      ccncf co wcel cA cc cc0 csn cdif vh cv wf cA cc vh cv cdv co cdm wss vx
      cv vh cv cfv c2 cexp co vx cv vy cA vy cv cP cmin co cmpt cfv wceq vx cA
      wral w3a simplr cA cc vh cv cncff syl wph vh cv cA cc ccncf co wcel wa
      cA cc cc0 csn cdif vh cv wf cA cc vh cv cdv co cdm wss vx cv vh cv cfv
      c2 cexp co vx cv vy cA vy cv cP cmin co cmpt cfv wceq vx cA wral w3a wa
      cA cc cc0 csn cdif vh cv wf cA cc vh cv cdv co cdm wss vx cv vh cv cfv
      c2 cexp co vx cv vy cA vy cv cP cmin co cmpt cfv wceq vx cA wral wph vh
      cv cA cc ccncf co wcel wa cA cc cc0 csn cdif vh cv wf cA cc vh cv cdv co
      cdm wss vx cv vh cv cfv c2 cexp co vx cv vy cA vy cv cP cmin co cmpt cfv
      wceq vx cA wral w3a simpr simp2d wph vh cv cA cc ccncf co wcel wa cA cc
      cc0 csn cdif vh cv wf cA cc vh cv cdv co cdm wss vx cv vh cv cfv c2 cexp
      co vx cv vy cA vy cv cP cmin co cmpt cfv wceq vx cA wral w3a wa vx cv vh
      cv cfv c2 cexp co vx cv vy cA vy cv cP cmin co cmpt cfv wceq vx cA wral
      vx cv vh cv cfv c2 cexp co vx cv cP cmin co wceq vx cA wral wph vh cv cA
      cc ccncf co wcel wa cA cc cc0 csn cdif vh cv wf cA cc vh cv cdv co cdm
      wss vx cv vh cv cfv c2 cexp co vx cv vy cA vy cv cP cmin co cmpt cfv
      wceq vx cA wral w3a wa cA cc cc0 csn cdif vh cv wf cA cc vh cv cdv co
      cdm wss vx cv vh cv cfv c2 cexp co vx cv vy cA vy cv cP cmin co cmpt cfv
      wceq vx cA wral wph vh cv cA cc ccncf co wcel wa cA cc cc0 csn cdif vh
      cv wf cA cc vh cv cdv co cdm wss vx cv vh cv cfv c2 cexp co vx cv vy cA
      vy cv cP cmin co cmpt cfv wceq vx cA wral w3a simpr simp3d wph vx cv vh
      cv cfv c2 cexp co vx cv vy cA vy cv cP cmin co cmpt cfv wceq vx cA wral
      vx cv vh cv cfv c2 cexp co vx cv cP cmin co wceq vx cA wral wb vh cv cA
      cc ccncf co wcel cA cc cc0 csn cdif vh cv wf cA cc vh cv cdv co cdm wss
      vx cv vh cv cfv c2 cexp co vx cv vy cA vy cv cP cmin co cmpt cfv wceq vx
      cA wral w3a wph vx cv vh cv cfv c2 cexp co vx cv vy cA vy cv cP cmin co
      cmpt cfv wceq vx cv vh cv cfv c2 cexp co vx cv cP cmin co wceq vx cA vx
      cv cA wcel vx cv vh cv cfv c2 cexp co vx cv vy cA vy cv cP cmin co cmpt
      cfv wceq vx cv vh cv cfv c2 cexp co vx cv cP cmin co wceq wb wph vx cv
      cA wcel vx cv vy cA vy cv cP cmin co cmpt cfv vx cv cP cmin co vx cv vh
      cv cfv c2 cexp co vy cA cP vx cv rmrtshiftval eqeq2d adantl ralbidva
      ad2antrr mpbid 3jca ex reximdva mpd $.
$}

${
  $d u A $.
  $( A proper subset of the plane omits a complex number. $)
  rmrtout $p |- ( A C. CC -> E. u e. CC -. u e. A ) $=
    cA cc wpss vu cv cc wcel vu cv cA wcel wn wa vu wex vu cv cA wcel wn vu cc
      wrex vu cA cc pssnel vu cv cA wcel wn vu cc df-rex sylibr $.
$}

${
  $d x h z u b $.
  $d x ph $.
  $d x A $.
  $d h ph $.
  $d h A $.
  $d z ph $.
  $d z A $.
  $d u ph $.
  $d u A $.
  $d b ph $.
  $d b A $.
  rmrtorigin.a $e |- ( ph -> ( ( A e. ( TopOpen ` CCfld ) /\ A C. CC ) /\ ( A
    =/= (/) /\ ( ( TopOpen ` CCfld ) |`t A ) e. SConn ) ) ) $.
  rmrtorigin.c $e |- ( ph -> ( z e. ( CC \ { 0 } ) |-> ( z ^ 2 ) ) e. ( ( (
    TopOpen ` CCfld ) |`t ( CC \ { 0 } ) ) CovMap ( ( TopOpen ` CCfld ) |`t (
    CC \ { 0 } ) ) ) ) $.
  $( The domain hypotheses furnish the omitted point and the holomorphic
    branch together. The point at which the lift is chosen need not be
    supplied. $)
  rmrtorigin $p |- ( ph -> E. u e. CC ( -. u e. A /\ E. h e. ( A -cn-> CC ) (
    h : A --> CC /\ A C_ dom ( CC _D h ) /\ A. x e. A ( ( h ` x ) ^ 2 ) = ( x
    - u ) ) ) ) $=
    wph vu cv cA wcel wn vu cc wrex vu cv cA wcel wn cA cc vh cv wf cA cc vh
      cv cdv co cdm wss vx cv vh cv cfv c2 cexp co vx cv vu cv cmin co wceq vx
      cA wral w3a vh cA cc ccncf co wrex wa vu cc wrex wph cA cc wpss vu cv cA
      wcel wn vu cc wrex wph cA ccnfld ctopn cfv wcel cA cc wpss cA c0 wne
      ccnfld ctopn cfv cA crest co csconn wcel wa rmrtorigin.a simplrd vu cA
      rmrtout syl wph vu cv cA wcel wn vu cv cA wcel wn cA cc vh cv wf cA cc
      vh cv cdv co cdm wss vx cv vh cv cfv c2 cexp co vx cv vu cv cmin co wceq
      vx cA wral w3a vh cA cc ccncf co wrex wa vu cc wph vu cv cc wcel wa vu
      cv cA wcel wn cA cc vh cv wf cA cc vh cv cdv co cdm wss vx cv vh cv cfv
      c2 cexp co vx cv vu cv cmin co wceq vx cA wral w3a vh cA cc ccncf co
      wrex wph vu cv cc wcel wa vu cv cA wcel wn cA cc vh cv wf cA cc vh cv
      cdv co cdm wss vx cv vh cv cfv c2 cexp co vx cv vu cv cmin co wceq vx cA
      wral w3a vh cA cc ccncf co wrex wph vu cv cc wcel wa vu cv cA wcel wn wa
      vb cv cA wcel cA cc vh cv wf cA cc vh cv cdv co cdm wss vx cv vh cv cfv
      c2 cexp co vx cv vu cv cmin co wceq vx cA wral w3a vh cA cc ccncf co
      wrex vb wph vb cv cA wcel vb wex vu cv cc wcel vu cv cA wcel wn wph cA
      c0 wne vb cv cA wcel vb wex wph cA ccnfld ctopn cfv wcel cA cc wpss wa
      cA c0 wne ccnfld ctopn cfv cA crest co csconn wcel rmrtorigin.a simprld
      vb cA n0 sylib ad2antrr wph vu cv cc wcel wa vu cv cA wcel wn wa vb cv
      cA wcel wa vx vz cA vu cv vh vb cv wph vu cv cc wcel wa vu cv cA wcel wn
      wa cA ccnfld ctopn cfv wcel vb cv cA wcel wph cA ccnfld ctopn cfv wcel
      vu cv cc wcel vu cv cA wcel wn wph cA ccnfld ctopn cfv wcel cA cc wpss
      cA c0 wne ccnfld ctopn cfv cA crest co csconn wcel wa rmrtorigin.a
      simplld ad2antrr adantr wph vu cv cc wcel wa vu cv cA wcel wn wa ccnfld
      ctopn cfv cA crest co csconn wcel vb cv cA wcel wph ccnfld ctopn cfv cA
      crest co csconn wcel vu cv cc wcel vu cv cA wcel wn wph cA ccnfld ctopn
      cfv wcel cA cc wpss wa cA c0 wne ccnfld ctopn cfv cA crest co csconn
      wcel rmrtorigin.a simprrd ad2antrr adantr wph vu cv cc wcel wa vu cv cA
      wcel wn wa vb cv cA wcel simpr wph vu cv cc wcel vu cv cA wcel wn vb cv
      cA wcel simpllr wph vu cv cc wcel wa vu cv cA wcel wn vb cv cA wcel
      simplr wph vu cv cc wcel wa vu cv cA wcel wn wa vz cc cc0 csn cdif vz cv
      c2 cexp co cmpt ccnfld ctopn cfv cc cc0 csn cdif crest co ccnfld ctopn
      cfv cc cc0 csn cdif crest co ccvm co wcel vb cv cA wcel wph vz cc cc0
      csn cdif vz cv c2 cexp co cmpt ccnfld ctopn cfv cc cc0 csn cdif crest co
      ccnfld ctopn cfv cc cc0 csn cdif crest co ccvm co wcel vu cv cc wcel vu
      cv cA wcel wn rmrtorigin.c ad2antrr adantr rmrtrootcov exlimddv ex ancld
      reximdva mpd $.
$}

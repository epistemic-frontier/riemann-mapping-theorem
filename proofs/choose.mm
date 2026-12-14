${
  $d x h $.
  $d x ph $.
  $d x A $.
  $d x G $.
  $d x O $.
  $d h ph $.
  $d h A $.
  $d h G $.
  $d h O $.
  rmrtbranch.o $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmrtbranch.s $e |- ( ph -> ( ( TopOpen ` CCfld ) |`t A ) e. SConn ) $.
  rmrtbranch.b $e |- ( ph -> O e. A ) $.
  rmrtbranch.f $e |- ( ph -> G : A --> CC ) $.
  rmrtbranch.d $e |- ( ph -> A C_ dom ( CC _D G ) ) $.
  rmrtbranch.n $e |- ( ph -> -. 0 e. ran G ) $.
  $( A nowhere vanishing holomorphic function on a pointed simply connected
    open set admits a nowhere vanishing holomorphic square root. $)
  rmrtbranch $p |- ( ph -> E. h e. ( A -cn-> CC ) ( h : A --> ( CC \ { 0 } )
    /\ A C_ dom ( CC _D h ) /\ A. x e. A ( ( h ` x ) ^ 2 ) = ( G ` x ) ) ) $=
    wph vx cA vh cG rmrtbranch.o wph cG cA cc cc0 csn cdif ccncf co wcel cA cc
      cc0 csn cdif cG wf wph cA cG wph cG cA cc ccncf co wcel cA cc wss wph cA
      cc cG rmrtbranch.f rmrtbranch.d rmancn cA cc cG cncfrss syl wph cA cc cG
      rmrtbranch.f rmrtbranch.d rmancn rmrtbranch.n rmexnz cA cc cc0 csn cdif
      cG cncff syl rmrtbranch.d wph vx cA vh cG cO rmrtbranch.o rmrtbranch.s
      rmrtbranch.b wph cA cc cG rmrtbranch.f rmrtbranch.d rmancn rmrtbranch.n
      rmexsqrt rmrtrootup $.
${
  $d x P $.
  $d h P $.
  $d v x h $.
  $d v ph $.
  $d v A $.
  $d v G $.
  $d v O $.
  $d v P $.
  rmrtbranch.p $e |- ( ph -> P e. CC ) $.
  rmrtbranch.q $e |- ( ph -> ( P ^ 2 ) = ( G ` O ) ) $.
  $( Prescribe the root value at a chosen point of the source. $)
  rmrtbranchp $p |- ( ph -> E. h e. ( A -cn-> CC ) ( ( h : A --> ( CC \ { 0 }
    ) /\ A C_ dom ( CC _D h ) /\ A. x e. A ( ( h ` x ) ^ 2 ) = ( G ` x ) ) /\
    ( h ` O ) = P ) ) $=
    wph cA cc cc0 csn cdif vh cv wf vx cv vh cv cfv c2 cexp co vx cv cG cfv
      wceq vx cA wral wa cO vh cv cfv cP wceq wa vh cA cc ccncf co wrex cA cc
      cc0 csn cdif vh cv wf cA cc vh cv cdv co cdm wss vx cv vh cv cfv c2 cexp
      co vx cv cG cfv wceq vx cA wral w3a cO vh cv cfv cP wceq wa vh cA cc
      ccncf co wrex wph vx cA cP vh cG cO rmrtbranch.o rmrtbranch.s
      rmrtbranch.b wph cA cc cG rmrtbranch.f rmrtbranch.d rmancn rmrtbranch.n
      rmrtbranch.p rmrtbranch.q rmexsqrtp wph cA cc cc0 csn cdif vh cv wf vx
      cv vh cv cfv c2 cexp co vx cv cG cfv wceq vx cA wral wa cO vh cv cfv cP
      wceq wa cA cc cc0 csn cdif vh cv wf cA cc vh cv cdv co cdm wss vx cv vh
      cv cfv c2 cexp co vx cv cG cfv wceq vx cA wral w3a cO vh cv cfv cP wceq
      wa vh cA cc ccncf co wph vh cv cA cc ccncf co wcel wa cA cc cc0 csn cdif
      vh cv wf vx cv vh cv cfv c2 cexp co vx cv cG cfv wceq vx cA wral wa cO
      vh cv cfv cP wceq wa cA cc cc0 csn cdif vh cv wf cA cc vh cv cdv co cdm
      wss vx cv vh cv cfv c2 cexp co vx cv cG cfv wceq vx cA wral w3a cO vh cv
      cfv cP wceq wa wph vh cv cA cc ccncf co wcel wa cA cc cc0 csn cdif vh cv
      wf vx cv vh cv cfv c2 cexp co vx cv cG cfv wceq vx cA wral wa cO vh cv
      cfv cP wceq wa wa cA cc cc0 csn cdif vh cv wf cA cc vh cv cdv co cdm wss
      vx cv vh cv cfv c2 cexp co vx cv cG cfv wceq vx cA wral w3a cO vh cv cfv
      cP wceq wph vh cv cA cc ccncf co wcel wa cA cc cc0 csn cdif vh cv wf vx
      cv vh cv cfv c2 cexp co vx cv cG cfv wceq vx cA wral wa cO vh cv cfv cP
      wceq wa wa cA cc cc0 csn cdif vh cv wf cA cc vh cv cdv co cdm wss vx cv
      vh cv cfv c2 cexp co vx cv cG cfv wceq vx cA wral wph vh cv cA cc ccncf
      co wcel wa cA cc cc0 csn cdif vh cv wf vx cv vh cv cfv c2 cexp co vx cv
      cG cfv wceq vx cA wral cO vh cv cfv cP wceq simprll wph vh cv cA cc
      ccncf co wcel wa cA cc cc0 csn cdif vh cv wf vx cv vh cv cfv c2 cexp co
      vx cv cG cfv wceq vx cA wral wa cO vh cv cfv cP wceq wa wa vv cA cG vh
      cv wph cA ccnfld ctopn cfv wcel vh cv cA cc ccncf co wcel cA cc cc0 csn
      cdif vh cv wf vx cv vh cv cfv c2 cexp co vx cv cG cfv wceq vx cA wral wa
      cO vh cv cfv cP wceq wa rmrtbranch.o ad2antrr wph vh cv cA cc ccncf co
      wcel cA cc cc0 csn cdif vh cv wf vx cv vh cv cfv c2 cexp co vx cv cG cfv
      wceq vx cA wral wa cO vh cv cfv cP wceq wa simplr wph cA cc cG wf vh cv
      cA cc ccncf co wcel cA cc cc0 csn cdif vh cv wf vx cv vh cv cfv c2 cexp
      co vx cv cG cfv wceq vx cA wral wa cO vh cv cfv cP wceq wa rmrtbranch.f
      ad2antrr wph cA cc cG cdv co cdm wss vh cv cA cc ccncf co wcel cA cc cc0
      csn cdif vh cv wf vx cv vh cv cfv c2 cexp co vx cv cG cfv wceq vx cA
      wral wa cO vh cv cfv cP wceq wa rmrtbranch.d ad2antrr wph vh cv cA cc
      ccncf co wcel wa cA cc cc0 csn cdif vh cv wf vx cv vh cv cfv c2 cexp co
      vx cv cG cfv wceq vx cA wral wa cO vh cv cfv cP wceq wa wa vv cv cA wcel
      wa vx cv vh cv cfv c2 cexp co vx cv cG cfv wceq vv cv vh cv cfv c2 cexp
      co vv cv cG cfv wceq vx cA vv cv vx cv vv cv wceq vx cv vh cv cfv c2
      cexp co vv cv vh cv cfv c2 cexp co vx cv cG cfv vv cv cG cfv vx cv vv cv
      wceq vx cv vh cv cfv vv cv vh cv cfv c2 cexp vx cv vv cv vh cv fveq2
      oveq1d vx cv vv cv cG fveq2 eqeq12d wph vh cv cA cc ccncf co wcel wa cA
      cc cc0 csn cdif vh cv wf vx cv vh cv cfv c2 cexp co vx cv cG cfv wceq vx
      cA wral wa cO vh cv cfv cP wceq wa wa vx cv vh cv cfv c2 cexp co vx cv
      cG cfv wceq vx cA wral vv cv cA wcel wph vh cv cA cc ccncf co wcel wa cA
      cc cc0 csn cdif vh cv wf vx cv vh cv cfv c2 cexp co vx cv cG cfv wceq vx
      cA wral cO vh cv cfv cP wceq simprlr adantr wph vh cv cA cc ccncf co
      wcel wa cA cc cc0 csn cdif vh cv wf vx cv vh cv cfv c2 cexp co vx cv cG
      cfv wceq vx cA wral wa cO vh cv cfv cP wceq wa wa vv cv cA wcel simpr
      rspcdva wph vh cv cA cc ccncf co wcel wa cA cc cc0 csn cdif vh cv wf vx
      cv vh cv cfv c2 cexp co vx cv cG cfv wceq vx cA wral wa cO vh cv cfv cP
      wceq wa wa vv cv cA wcel wa vv cv cG cfv cc cc0 csn cdif wcel vv cv cG
      cfv cc0 wne wph vh cv cA cc ccncf co wcel wa cA cc cc0 csn cdif vh cv wf
      vx cv vh cv cfv c2 cexp co vx cv cG cfv wceq vx cA wral wa cO vh cv cfv
      cP wceq wa wa cA cc cc0 csn cdif vv cv cG wph cA cc cc0 csn cdif cG wf
      vh cv cA cc ccncf co wcel cA cc cc0 csn cdif vh cv wf vx cv vh cv cfv c2
      cexp co vx cv cG cfv wceq vx cA wral wa cO vh cv cfv cP wceq wa wph cG
      cA cc cc0 csn cdif ccncf co wcel cA cc cc0 csn cdif cG wf wph cA cG wph
      cG cA cc ccncf co wcel cA cc wss wph cA cc cG rmrtbranch.f rmrtbranch.d
      rmancn cA cc cG cncfrss syl wph cA cc cG rmrtbranch.f rmrtbranch.d
      rmancn rmrtbranch.n rmexnz cA cc cc0 csn cdif cG cncff syl ad2antrr
      ffvelcdmda vv cv cG cfv cc cc0 eldifsni syl rmmbhol wph vh cv cA cc
      ccncf co wcel wa cA cc cc0 csn cdif vh cv wf vx cv vh cv cfv c2 cexp co
      vx cv cG cfv wceq vx cA wral cO vh cv cfv cP wceq simprlr 3jca wph vh cv
      cA cc ccncf co wcel wa cA cc cc0 csn cdif vh cv wf vx cv vh cv cfv c2
      cexp co vx cv cG cfv wceq vx cA wral wa cO vh cv cfv cP wceq simprr jca
      ex reximdva mpd $.
$}

$}

${
  $d x z h u $.
  $d x A $.
  $d z A $.
  $d h A $.
  $d u A $.
  $( Every nonempty simply connected proper open subset of the complex plane
    supplies a point outside it and a holomorphic square root of the
    translated coordinate. $)
  rmrtpick $p |- ( ( ( A e. ( TopOpen ` CCfld ) /\ A C. CC ) /\ ( A =/= (/) /\
    ( ( TopOpen ` CCfld ) |`t A ) e. SConn ) ) -> E. u e. CC ( -. u e. A /\ E.
    h e. ( A -cn-> CC ) ( h : A --> CC /\ A C_ dom ( CC _D h ) /\ A. x e. A (
    ( h ` x ) ^ 2 ) = ( x - u ) ) ) ) $=
    cA ccnfld ctopn cfv wcel cA cc wpss wa cA c0 wne ccnfld ctopn cfv cA crest
      co csconn wcel wa wa vx vz vu cA vh cA ccnfld ctopn cfv wcel cA cc wpss
      wa cA c0 wne ccnfld ctopn cfv cA crest co csconn wcel wa wa id vz cc cc0
      csn cdif vz cv c2 cexp co cmpt ccnfld ctopn cfv cc cc0 csn cdif crest co
      ccnfld ctopn cfv cc cc0 csn cdif crest co ccvm co wcel cA ccnfld ctopn
      cfv wcel cA cc wpss wa cA c0 wne ccnfld ctopn cfv cA crest co csconn
      wcel wa wa vz rmexsqcov a1i rmrtorigin $.
$}

${
  $d x h u b $.
  $d x ph $.
  $d x A $.
  $d h ph $.
  $d h A $.
  $d u ph $.
  $d u A $.
  $d b ph $.
  $d b A $.
  $d h ps $.
  $d u ps $.
  $d b ps $.
  rmrtdisch.d $e |- ( ph -> ( ( A e. ( TopOpen ` CCfld ) /\ A C. CC ) /\ ( A
    =/= (/) /\ ( ( TopOpen ` CCfld ) |`t A ) e. SConn ) ) ) $.
  rmrtdisch.i $e |- ( ( ( ( ( ( ph /\ b e. A ) /\ u e. CC ) /\ -. u e. A ) /\
    h e. ( A -cn-> CC ) ) /\ ( h : A --> CC /\ A C_ dom ( CC _D h ) /\ A. x e.
    A ( ( h ` x ) ^ 2 ) = ( x - u ) ) ) -> ps ) $.
  $( Eliminate the auxiliary base point, omitted point and square-root branch
    from any conclusion independent of those choices. $)
  rmrtdisch $p |- ( ph -> ps ) $=
    wph vb cv cA wcel wps vb wph cA c0 wne vb cv cA wcel vb wex wph cA ccnfld
      ctopn cfv wcel cA cc wpss wa cA c0 wne ccnfld ctopn cfv cA crest co
      csconn wcel rmrtdisch.d simprld vb cA n0 sylib wph vb cv cA wcel wa vu
      cv cA wcel wn cA cc vh cv wf cA cc vh cv cdv co cdm wss vx cv vh cv cfv
      c2 cexp co vx cv vu cv cmin co wceq vx cA wral w3a vh cA cc ccncf co
      wrex wa vu cc wrex wps wph vu cv cA wcel wn cA cc vh cv wf cA cc vh cv
      cdv co cdm wss vx cv vh cv cfv c2 cexp co vx cv vu cv cmin co wceq vx cA
      wral w3a vh cA cc ccncf co wrex wa vu cc wrex vb cv cA wcel wph cA
      ccnfld ctopn cfv wcel cA cc wpss wa cA c0 wne ccnfld ctopn cfv cA crest
      co csconn wcel wa wa vu cv cA wcel wn cA cc vh cv wf cA cc vh cv cdv co
      cdm wss vx cv vh cv cfv c2 cexp co vx cv vu cv cmin co wceq vx cA wral
      w3a vh cA cc ccncf co wrex wa vu cc wrex rmrtdisch.d vx vu cA vh
      rmrtpick syl adantr wph vb cv cA wcel wa vu cv cA wcel wn cA cc vh cv wf
      cA cc vh cv cdv co cdm wss vx cv vh cv cfv c2 cexp co vx cv vu cv cmin
      co wceq vx cA wral w3a vh cA cc ccncf co wrex wa wps vu cc wph vb cv cA
      wcel wa vu cv cc wcel wa vu cv cA wcel wn cA cc vh cv wf cA cc vh cv cdv
      co cdm wss vx cv vh cv cfv c2 cexp co vx cv vu cv cmin co wceq vx cA
      wral w3a vh cA cc ccncf co wrex wps wph vb cv cA wcel wa vu cv cc wcel
      wa vu cv cA wcel wn cA cc vh cv wf cA cc vh cv cdv co cdm wss vx cv vh
      cv cfv c2 cexp co vx cv vu cv cmin co wceq vx cA wral w3a vh cA cc ccncf
      co wrex wps wi wph vb cv cA wcel wa vu cv cc wcel wa vu cv cA wcel wn wa
      cA cc vh cv wf cA cc vh cv cdv co cdm wss vx cv vh cv cfv c2 cexp co vx
      cv vu cv cmin co wceq vx cA wral w3a wps vh cA cc ccncf co wph vb cv cA
      wcel wa vu cv cc wcel wa vu cv cA wcel wn wa vh cv cA cc ccncf co wcel
      wa cA cc vh cv wf cA cc vh cv cdv co cdm wss vx cv vh cv cfv c2 cexp co
      vx cv vu cv cmin co wceq vx cA wral w3a wps rmrtdisch.i ex rexlimdva ex
      impd rexlimdva mpd exlimddv $.
$}

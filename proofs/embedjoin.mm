${
  $d f v r y $.
  $d f ph $.
  $d f A $.
  $d f P $.
  $d f H $.
  $d f Z $.
  $d v ph $.
  $d v A $.
  $d v P $.
  $d v H $.
  $d v Z $.
  $d r ph $.
  $d r A $.
  $d r P $.
  $d r H $.
  $d r Z $.
  $d y ph $.
  $d y A $.
  $d y P $.
  $d y H $.
  $d y Z $.
  rmrtembedstep.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmrtembedstep.2 $e |- ( ph -> P e. CC ) $.
  rmrtembedstep.3 $e |- ( ph -> -. P e. A ) $.
  rmrtembedstep.4 $e |- ( ph -> H : A --> CC ) $.
  rmrtembedstep.5 $e |- ( ph -> A C_ dom ( CC _D H ) ) $.
  rmrtembedstep.6 $e |- ( ( ph /\ y e. A ) -> ( ( H ` y ) ^ 2 ) = ( y - P ) )
    $.
  rmrtembedstep.7 $e |- ( ph -> Z e. A ) $.
  $( The holomorphic root of a translated coordinate gives a biholomorphic
    embedding with bounded image containing zero. $)
  rmrtembedstep $p |- ( ph -> E. v e. ( TopOpen ` CCfld ) ( v C_ ( 0 ( ball `
    ( abs o. - ) ) 1 ) /\ 0 e. v /\ E. f ( f : A -1-1-onto-> v /\ A C_ dom (
    CC _D f ) /\ v C_ dom ( CC _D `' f ) ) ) ) $=
    wph vy vv cA vf cH cZ vr rmrtembedstep.1 wph vy cA cP cH rmrtembedstep.1
      rmrtembedstep.2 rmrtembedstep.3 rmrtembedstep.4 rmrtembedstep.5
      rmrtembedstep.6 rmanhinj rmrtembedstep.5 wph vy cA cP cH rmrtembedstep.1
      rmrtembedstep.2 rmrtembedstep.3 rmrtembedstep.4 rmrtembedstep.5
      rmrtembedstep.6 rmanhopn wph vy cA cP cH rmrtembedstep.1 rmrtembedstep.2
      rmrtembedstep.3 rmrtembedstep.4 rmrtembedstep.5 rmrtembedstep.6 rmanhinv
      rmrtembedstep.7 wph vy cA cP cH cZ vr rmrtembedstep.1 rmrtembedstep.2
      rmrtembedstep.3 rmrtembedstep.4 rmrtembedstep.5 rmrtembedstep.6
      rmrtembedstep.7 rmanhgap rmrtnormal $.
$}

${
  $d x y h b u v f $.
  $d x ph $.
  $d x A $.
  $d y ph $.
  $d y A $.
  $d h ph $.
  $d h A $.
  $d b ph $.
  $d b A $.
  $d u ph $.
  $d u A $.
  $d v ph $.
  $d v A $.
  $d f ph $.
  $d f A $.
  rmrtembedd.a $e |- ( ph -> ( ( A e. ( TopOpen ` CCfld ) /\ A C. CC ) /\ ( A
    =/= (/) /\ ( ( TopOpen ` CCfld ) |`t A ) e. SConn ) ) ) $.
  $( The unpointed domain conditions alone suffice for a biholomorphic
    embedding into the disk with image containing zero. $)
  rmrtembedd $p |- ( ph -> E. v e. ( TopOpen ` CCfld ) ( v C_ ( 0 ( ball ` (
    abs o. - ) ) 1 ) /\ 0 e. v /\ E. f ( f : A -1-1-onto-> v /\ A C_ dom ( CC
    _D f ) /\ v C_ dom ( CC _D `' f ) ) ) ) $=
    wph vv cv cc0 c1 cabs cmin ccom cbl cfv co wss cc0 vv cv wcel cA vv cv vf
      cv wf1o cA cc vf cv cdv co cdm wss vv cv cc vf cv ccnv cdv co cdm wss
      w3a vf wex w3a vv ccnfld ctopn cfv wrex vx vu cA vh vb rmrtembedd.a wph
      vb cv cA wcel wa vu cv cc wcel wa vu cv cA wcel wn wa vh cv cA cc ccncf
      co wcel wa cA cc vh cv wf cA cc vh cv cdv co cdm wss vx cv vh cv cfv c2
      cexp co vx cv vu cv cmin co wceq vx cA wral w3a wa vy vv cA vu cv vf vh
      cv vb cv wph vb cv cA wcel wa vu cv cc wcel wa vu cv cA wcel wn wa vh cv
      cA cc ccncf co wcel wa cA ccnfld ctopn cfv wcel cA cc vh cv wf cA cc vh
      cv cdv co cdm wss vx cv vh cv cfv c2 cexp co vx cv vu cv cmin co wceq vx
      cA wral w3a wph vb cv cA wcel wa vu cv cc wcel wa cA ccnfld ctopn cfv
      wcel vu cv cA wcel wn vh cv cA cc ccncf co wcel wph cA ccnfld ctopn cfv
      wcel vb cv cA wcel vu cv cc wcel wph cA ccnfld ctopn cfv wcel cA cc wpss
      cA c0 wne ccnfld ctopn cfv cA crest co csconn wcel wa rmrtembedd.a
      simplld ad2antrr ad2antrr adantr wph vb cv cA wcel wa vu cv cc wcel wa
      vu cv cA wcel wn wa vu cv cc wcel vh cv cA cc ccncf co wcel cA cc vh cv
      wf cA cc vh cv cdv co cdm wss vx cv vh cv cfv c2 cexp co vx cv vu cv
      cmin co wceq vx cA wral w3a wph vb cv cA wcel wa vu cv cc wcel vu cv cA
      wcel wn simplr ad2antrr wph vb cv cA wcel wa vu cv cc wcel wa vu cv cA
      wcel wn wa vu cv cA wcel wn vh cv cA cc ccncf co wcel cA cc vh cv wf cA
      cc vh cv cdv co cdm wss vx cv vh cv cfv c2 cexp co vx cv vu cv cmin co
      wceq vx cA wral w3a wph vb cv cA wcel wa vu cv cc wcel wa vu cv cA wcel
      wn simpr ad2antrr wph vb cv cA wcel wa vu cv cc wcel wa vu cv cA wcel wn
      wa vh cv cA cc ccncf co wcel wa cA cc vh cv wf cA cc vh cv cdv co cdm
      wss vx cv vh cv cfv c2 cexp co vx cv vu cv cmin co wceq vx cA wral w3a
      wa cA cc vh cv wf cA cc vh cv cdv co cdm wss vx cv vh cv cfv c2 cexp co
      vx cv vu cv cmin co wceq vx cA wral wph vb cv cA wcel wa vu cv cc wcel
      wa vu cv cA wcel wn wa vh cv cA cc ccncf co wcel wa cA cc vh cv wf cA cc
      vh cv cdv co cdm wss vx cv vh cv cfv c2 cexp co vx cv vu cv cmin co wceq
      vx cA wral w3a simpr simp1d wph vb cv cA wcel wa vu cv cc wcel wa vu cv
      cA wcel wn wa vh cv cA cc ccncf co wcel wa cA cc vh cv wf cA cc vh cv
      cdv co cdm wss vx cv vh cv cfv c2 cexp co vx cv vu cv cmin co wceq vx cA
      wral w3a wa cA cc vh cv wf cA cc vh cv cdv co cdm wss vx cv vh cv cfv c2
      cexp co vx cv vu cv cmin co wceq vx cA wral wph vb cv cA wcel wa vu cv
      cc wcel wa vu cv cA wcel wn wa vh cv cA cc ccncf co wcel wa cA cc vh cv
      wf cA cc vh cv cdv co cdm wss vx cv vh cv cfv c2 cexp co vx cv vu cv
      cmin co wceq vx cA wral w3a simpr simp2d wph vb cv cA wcel wa vu cv cc
      wcel wa vu cv cA wcel wn wa vh cv cA cc ccncf co wcel wa cA cc vh cv wf
      cA cc vh cv cdv co cdm wss vx cv vh cv cfv c2 cexp co vx cv vu cv cmin
      co wceq vx cA wral w3a wa vy cv cA wcel wa vx cv vh cv cfv c2 cexp co vx
      cv vu cv cmin co wceq vy cv vh cv cfv c2 cexp co vy cv vu cv cmin co
      wceq vx cA vy cv vx cv vy cv wceq vx cv vh cv cfv c2 cexp co vy cv vh cv
      cfv c2 cexp co vx cv vu cv cmin co vy cv vu cv cmin co vx cv vy cv wceq
      vx cv vh cv cfv vy cv vh cv cfv c2 cexp vx cv vy cv vh cv fveq2 oveq1d
      vx cv vy cv vu cv cmin oveq1 eqeq12d wph vb cv cA wcel wa vu cv cc wcel
      wa vu cv cA wcel wn wa vh cv cA cc ccncf co wcel wa cA cc vh cv wf cA cc
      vh cv cdv co cdm wss vx cv vh cv cfv c2 cexp co vx cv vu cv cmin co wceq
      vx cA wral w3a wa vx cv vh cv cfv c2 cexp co vx cv vu cv cmin co wceq vx
      cA wral vy cv cA wcel wph vb cv cA wcel wa vu cv cc wcel wa vu cv cA
      wcel wn wa vh cv cA cc ccncf co wcel wa cA cc vh cv wf cA cc vh cv cdv
      co cdm wss vx cv vh cv cfv c2 cexp co vx cv vu cv cmin co wceq vx cA
      wral w3a wa cA cc vh cv wf cA cc vh cv cdv co cdm wss vx cv vh cv cfv c2
      cexp co vx cv vu cv cmin co wceq vx cA wral wph vb cv cA wcel wa vu cv
      cc wcel wa vu cv cA wcel wn wa vh cv cA cc ccncf co wcel wa cA cc vh cv
      wf cA cc vh cv cdv co cdm wss vx cv vh cv cfv c2 cexp co vx cv vu cv
      cmin co wceq vx cA wral w3a simpr simp3d adantr wph vb cv cA wcel wa vu
      cv cc wcel wa vu cv cA wcel wn wa vh cv cA cc ccncf co wcel wa cA cc vh
      cv wf cA cc vh cv cdv co cdm wss vx cv vh cv cfv c2 cexp co vx cv vu cv
      cmin co wceq vx cA wral w3a wa vy cv cA wcel simpr rspcdva wph vb cv cA
      wcel wa vu cv cc wcel wa vu cv cA wcel wn wa vb cv cA wcel vh cv cA cc
      ccncf co wcel cA cc vh cv wf cA cc vh cv cdv co cdm wss vx cv vh cv cfv
      c2 cexp co vx cv vu cv cmin co wceq vx cA wral w3a wph vb cv cA wcel vu
      cv cc wcel vu cv cA wcel wn simpllr ad2antrr rmrtembedstep rmrtdisch $.
$}

${
  $d v f $.
  $d A v $.
  $d A f $.
  $( Every nonempty simply connected proper open subset of the complex plane
    admits a biholomorphism onto an open subset of the unit disk containing
    zero. $)
  rmembed $p |- ( ( ( A e. ( TopOpen ` CCfld ) /\ A C. CC ) /\ ( A =/= (/) /\
    ( ( TopOpen ` CCfld ) |`t A ) e. SConn ) ) -> E. v e. ( TopOpen ` CCfld )
    ( v C_ ( 0 ( ball ` ( abs o. - ) ) 1 ) /\ 0 e. v /\ E. f ( f : A
    -1-1-onto-> v /\ A C_ dom ( CC _D f ) /\ v C_ dom ( CC _D `' f ) ) ) ) $=
    cA ccnfld ctopn cfv wcel cA cc wpss wa cA c0 wne ccnfld ctopn cfv cA crest
      co csconn wcel wa wa vv cA vf cA ccnfld ctopn cfv wcel cA cc wpss wa cA
      c0 wne ccnfld ctopn cfv cA crest co csconn wcel wa wa id rmrtembedd $.
$}

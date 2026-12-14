${
  $d v ph $.
  $d v R $.
  $d v C $.
  $d v F $.
  $d v A $.
  $d v Z $.
  $d y v $.
  $d y ph $.
  $d y R $.
  $d y C $.
  $d y F $.
  $d y A $.
  $d y Z $.
  rmblrv.1 $e |- ( ph -> R e. RR ) $.
  rmblrv.2 $e |- ( ph -> 0 < R ) $.
  rmblrv.3 $e |- ( ph -> R < 1 ) $.
  rmblrv.4 $e |- ( ph -> C e. CC ) $.
  rmblrv.5 $e |- ( ph -> ( abs ` C ) = 1 ) $.
  rmblrv.6 $e |- ( ph -> F : A --> ( 0 ( ball ` ( abs o. - ) ) 1 ) ) $.
  rmblrv.7 $e |- ( ph -> Z e. A ) $.
  $( Evaluate the pulled-back radicand with independent bound and evaluation
    variables. $)
  rmblrv $p |- ( ph -> ( ( v e. A |-> ( ( R - ( C x. ( F ` v ) ) ) / ( 1 - ( R
    x. ( C x. ( F ` v ) ) ) ) ) ) ` Z ) = ( ( R - ( C x. ( F ` Z ) ) ) / ( 1 -
    ( R x. ( C x. ( F ` Z ) ) ) ) ) ) $=
    wph cZ vy cc0 c1 cabs cmin ccom cbl cfv co cR cC vy cv cmul co cmin co c1
      cR cC vy cv cmul co cmul co cmin co cdiv co cmpt cF ccom cfv cZ cF cfv
      vy cc0 c1 cabs cmin ccom cbl cfv co cR cC vy cv cmul co cmin co c1 cR cC
      vy cv cmul co cmul co cmin co cdiv co cmpt cfv cZ vv cA cR cC vv cv cF
      cfv cmul co cmin co c1 cR cC vv cv cF cfv cmul co cmul co cmin co cdiv
      co cmpt cfv cR cC cZ cF cfv cmul co cmin co c1 cR cC cZ cF cfv cmul co
      cmul co cmin co cdiv co wph cA cc0 c1 cabs cmin ccom cbl cfv co cZ vy
      cc0 c1 cabs cmin ccom cbl cfv co cR cC vy cv cmul co cmin co c1 cR cC vy
      cv cmul co cmul co cmin co cdiv co cmpt cF rmblrv.6 rmblrv.7 fvco3d wph
      cZ vy cc0 c1 cabs cmin ccom cbl cfv co cR cC vy cv cmul co cmin co c1 cR
      cC vy cv cmul co cmul co cmin co cdiv co cmpt cF ccom vv cA cR cC vv cv
      cF cfv cmul co cmin co c1 cR cC vv cv cF cfv cmul co cmul co cmin co
      cdiv co cmpt wph vv vy cA cC cR cF rmblrv.1 rmblrv.2 rmblrv.3 rmblrv.4
      rmblrv.5 rmblrv.6 rmblradco fveq1d wph vy cC cR cZ cF cfv rmblrv.1
      rmblrv.2 rmblrv.3 rmblrv.4 rmblrv.5 wph cA cc0 c1 cabs cmin ccom cbl cfv
      co cZ cF rmblrv.6 rmblrv.7 ffvelcdmd rmblrafv 3eqtr3d $.
$}

${
  $d q A $.
  $d q F $.
  $d q G $.
  $d q Q $.
  rmblrex.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmblrex.2 $e |- ( ph -> Q : A --> ( 0 ( ball ` ( abs o. - ) ) 1 ) ) $.
  rmblrex.3 $e |- ( ph -> ( Q ` 0 ) = 0 ) $.
  rmblrex.4 $e |- ( ph -> A C_ dom ( CC _D Q ) ) $.
  rmblrex.5 $e |- ( ph -> ( G o. Q ) = F ) $.
  $( An explicit normalized holomorphic disk map witnessing the factorization
    yields a witness in the function space. $)
  rmblrex $p |- ( ph -> E. q e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m A ) ( ( q
    ` 0 ) = 0 /\ A C_ dom ( CC _D q ) /\ ( G o. q ) = F ) ) $=
    wph cc0 vq cv cfv cc0 wceq cA cc vq cv cdv co cdm wss cG vq cv ccom cF
      wceq w3a cc0 cQ cfv cc0 wceq cA cc cQ cdv co cdm wss cG cQ ccom cF wceq
      w3a vq cQ cc0 c1 cabs cmin ccom cbl cfv co cA cmap co vq cv cQ wceq cc0
      vq cv cfv cc0 wceq cc0 cQ cfv cc0 wceq cA cc vq cv cdv co cdm wss cA cc
      cQ cdv co cdm wss cG vq cv ccom cF wceq cG cQ ccom cF wceq vq cv cQ wceq
      cc0 vq cv cfv cc0 cQ cfv cc0 cc0 vq cv cQ fveq1 eqeq1d vq cv cQ wceq cc
      vq cv cdv co cdm cc cQ cdv co cdm cA vq cv cQ wceq cc vq cv cdv co cc cQ
      cdv co vq cv cQ cc cdv oveq2 dmeqd sseq2d vq cv cQ wceq cG vq cv ccom cG
      cQ ccom cF vq cv cQ cG coeq2 eqeq1d 3anbi123d wph cQ cc0 c1 cabs cmin
      ccom cbl cfv co cA cmap co wcel cA cc0 c1 cabs cmin ccom cbl cfv co cQ
      wf rmblrex.2 wph cc0 c1 cabs cmin ccom cbl cfv co cA cQ ccnfld ctopn cfv
      ccnfld ctopn cfv cc0 c1 cabs cmin ccom cbl cfv co ccnfld ctopn cfv wcel
      wph rmdkbop a1i rmblrex.1 elmapd mpbird wph cc0 cQ cfv cc0 wceq cA cc cQ
      cdv co cdm wss cG cQ ccom cF wceq rmblrex.3 rmblrex.4 rmblrex.5 3jca
      rspcedvdw $.
$}

${
  $d u A $.
  $d u G $.
  $d u H $.
  $d u x $.
  $d x ph $.
  $d x A $.
  $d x G $.
  $d x H $.
  rmblspec.all $e |- ( ph -> A. u e. A ( ( H ` u ) ^ 2 ) = ( G ` u ) ) $.
  $( Specialization of the square-root identity at a point of the source. $)
  rmblspec $p |- ( ( ph /\ x e. A ) -> ( ( H ` x ) ^ 2 ) = ( G ` x ) ) $=
    wph vx cv cA wcel wa vu cv cH cfv c2 cexp co vu cv cG cfv wceq vx cv cH
      cfv c2 cexp co vx cv cG cfv wceq vu cA vx cv vu cv vx cv wceq vu cv cH
      cfv c2 cexp co vx cv cH cfv c2 cexp co vu cv cG cfv vx cv cG cfv vu cv
      vx cv wceq vu cv cH cfv vx cv cH cfv c2 cexp vu cv vx cv cH fveq2 oveq1d
      vu cv vx cv cG fveq2 eqeq12d wph vu cv cH cfv c2 cexp co vu cv cG cfv
      wceq vu cA wral vx cv cA wcel rmblspec.all adantr wph vx cv cA wcel
      simpr rspcdva $.
$}

${
  $d x ph $.
  $d x A $.
  $d x G $.
  rmblnf.1 $e |- ( ph -> G : A --> CC ) $.
  rmblnf.2 $e |- ( ph -> -. 0 e. ran G ) $.
  $( A function whose range omits zero has nonzero values. $)
  rmblnf $p |- ( ( ph /\ x e. A ) -> ( G ` x ) =/= 0 ) $=
    wph vx cv cA wcel wa vx cv cG cfv cG crn wcel vx cv cG cfv cc0 wne wph vx
      cv cA wcel wa cA vx cv cG wph cG cA wfn vx cv cA wcel wph cA cc cG
      rmblnf.1 ffnd adantr wph vx cv cA wcel simpr fnfvelrnd wph vx cv cG cfv
      cG crn wcel vx cv cG cfv cc0 wne wi vx cv cA wcel wph cc0 cG crn wcel wn
      vx cv cG cfv cG crn wcel vx cv cG cfv cc0 wne wi rmblnf.2 cc0 cG crn vx
      cv cG cfv nelelne syl adantr mpd $.
$}

${
  $d u h v z $.
  $d h ph $.
  $d h A $.
  $d h R $.
  $d h C $.
  $d h F $.
  $d u ph $.
  $d u A $.
  $d u R $.
  $d u C $.
  $d u F $.
  $d v ph $.
  $d v A $.
  $d v R $.
  $d v C $.
  $d v F $.
  $d z R $.
  rmblcov.1 $e |- ( ph -> R e. RR ) $.
  rmblcov.2 $e |- ( ph -> 0 < R ) $.
  rmblcov.3 $e |- ( ph -> R < 1 ) $.
  rmblcov.4 $e |- ( ph -> C e. CC ) $.
  rmblcov.5 $e |- ( ph -> ( abs ` C ) = 1 ) $.
  rmblcov.6 $e |- ( ph -> F : A --> ( 0 ( ball ` ( abs o. - ) ) 1 ) ) $.
  rmblcov.7 $e |- ( ph -> A C_ dom ( CC _D F ) ) $.
  rmblcov.8 $e |- ( ph -> 0 e. A ) $.
  rmblcov.9 $e |- ( ph -> ( F ` 0 ) = 0 ) $.
  rmblcov.10 $e |- ( ph -> -. ( R / C ) e. ran F ) $.
  rmblcov.11 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmblcov.12 $e |- ( ph -> ( ( TopOpen ` CCfld ) |`t A ) e. SConn ) $.
  rmblcov.13 $e |- ( ph -> ( z e. ( CC \ { 0 } ) |-> ( z ^ 2 ) ) e. ( ( (
    TopOpen ` CCfld ) |`t ( CC \ { 0 } ) ) CovMap ( ( TopOpen ` CCfld ) |`t (
    CC \ { 0 } ) ) ) ) $.
  $( Lift the pulled-back radicand through the punctured-plane squaring cover.
    The prescribed value is the positive root of the omitted radius. $)
  rmblcov $p |- ( ph -> E. h e. ( A -cn-> CC ) ( ( h : A --> ( CC \ { 0 } ) /\
    A. u e. A ( ( h ` u ) ^ 2 ) = ( ( v e. A |-> ( ( R - ( C x. ( F ` v ) ) )
    / ( 1 - ( R x. ( C x. ( F ` v ) ) ) ) ) ) ` u ) ) /\ ( h ` 0 ) = ( sqrt `
    R ) ) ) $=
    wph vu vz cA cR csqrt cfv vh vv cA cR cC vv cv cF cfv cmul co cmin co c1
      cR cC vv cv cF cfv cmul co cmul co cmin co cdiv co cmpt cc0 rmblcov.11
      rmblcov.12 rmblcov.8 wph cA cc vv cA cR cC vv cv cF cfv cmul co cmin co
      c1 cR cC vv cv cF cfv cmul co cmul co cmin co cdiv co cmpt wph vv cA cC
      cR cF rmblcov.1 rmblcov.2 rmblcov.3 rmblcov.4 rmblcov.5 rmblcov.6
      rmblradf wph vv cA cC cR cF rmblcov.1 rmblcov.2 rmblcov.3 rmblcov.4
      rmblcov.5 rmblcov.6 rmblcov.7 rmblradh rmancn wph vv cA cC cR cF
      rmblcov.1 rmblcov.2 rmblcov.3 rmblcov.4 rmblcov.5 rmblcov.6 rmblcov.7
      rmblcov.10 rmblradnr rmblcov.13 wph cR wph cR rmblcov.1 recnd sqrtcld
      wph cR csqrt cfv c2 cexp co cR cc0 vv cA cR cC vv cv cF cfv cmul co cmin
      co c1 cR cC vv cv cF cfv cmul co cmul co cmin co cdiv co cmpt cfv wph cR
      wph cR rmblcov.1 recnd sqsqrtd wph vv cA cC cR cF rmblcov.1 rmblcov.2
      rmblcov.3 rmblcov.4 rmblcov.5 rmblcov.6 rmblcov.8 rmblcov.9 rmblrad0
      eqtr4d rmexrootp $.
$}

${
  $d x u t q $.
  $d x ph $.
  $d x A $.
  $d x F $.
  $d x C $.
  $d x R $.
  $d x G $.
  $d x H $.
  $d t ph $.
  $d t A $.
  $d t F $.
  $d t C $.
  $d t R $.
  $d t G $.
  $d t H $.
  $d u A $.
  $d u G $.
  $d u H $.
  $d q A $.
  $d q R $.
  $d q C $.
  $d q F $.
  $d q H $.
  rmblbr.1 $e |- ( ph -> R e. RR ) $.
  rmblbr.2 $e |- ( ph -> 0 < R ) $.
  rmblbr.3 $e |- ( ph -> R < 1 ) $.
  rmblbr.4 $e |- ( ph -> C e. CC ) $.
  rmblbr.5 $e |- ( ph -> ( abs ` C ) = 1 ) $.
  rmblbr.6 $e |- ( ph -> F : A --> ( 0 ( ball ` ( abs o. - ) ) 1 ) ) $.
  rmblbr.7 $e |- ( ph -> 0 e. A ) $.
  rmblbr.8 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmblbr.9 $e |- ( ph -> G : A --> CC ) $.
  rmblbr.10 $e |- ( ph -> A C_ dom ( CC _D G ) ) $.
  rmblbr.11 $e |- ( ph -> -. 0 e. ran G ) $.
  rmblbr.val $e |- ( ( ph /\ x e. A ) -> ( G ` x ) = ( ( R - ( C x. ( F ` x )
    ) ) / ( 1 - ( R x. ( C x. ( F ` x ) ) ) ) ) ) $.
  rmblbrlift.1 $e |- ( ph -> H e. ( A -cn-> CC ) ) $.
  rmblbrlift.2 $e |- ( ph -> A. u e. A ( ( H ` u ) ^ 2 ) = ( G ` u ) ) $.
  rmblbrlift.3 $e |- ( ph -> ( H ` 0 ) = ( sqrt ` R ) ) $.
  $( A continuous normalized root of the nonvanishing holomorphic radicand is
    holomorphic. It determines a normalized holomorphic factor of F on the
    original source. $)
  rmblbranch $p |- ( ph -> E. q e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m A ) (
    ( q ` 0 ) = 0 /\ A C_ dom ( CC _D q ) /\ ( ( t e. ( 0 ( ball ` ( abs o. -
    ) ) 1 ) |-> ( t x. ( ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) - ( C x. t )
    ) / ( 1 - ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) x. ( C x. t ) ) ) ) ) )
    o. q ) = F ) ) $=
    wph cA vt cc0 c1 cabs cmin ccom cbl cfv co cC ccj cfv cR csqrt cfv vt cv
      cmin co c1 cR csqrt cfv vt cv cmul co cmin co cdiv co cmul co cmpt cH
      ccom cF vt cc0 c1 cabs cmin ccom cbl cfv co vt cv c2 cR csqrt cfv cmul
      co c1 cR caddc co cdiv co cC vt cv cmul co cmin co c1 c2 cR csqrt cfv
      cmul co c1 cR caddc co cdiv co cC vt cv cmul co cmul co cmin co cdiv co
      cmul co cmpt vq rmblbr.8 wph vx vt cA cC cR cF cH rmblbr.1 rmblbr.2
      rmblbr.3 rmblbr.4 rmblbr.5 rmblbr.6 wph cH cA cc ccncf co wcel cA cc cH
      wf rmblbrlift.1 cA cc cH cncff syl wph vx cv cA wcel wa vx cv cH cfv c2
      cexp co vx cv cG cfv cR cC vx cv cF cfv cmul co cmin co c1 cR cC vx cv
      cF cfv cmul co cmul co cmin co cdiv co wph vx vu cA cG cH rmblbrlift.2
      rmblspec rmblbr.val eqtrd rmblxf wph vx vt cA cC cR cF cH rmblbr.1
      rmblbr.2 rmblbr.3 rmblbr.4 rmblbr.5 rmblbr.6 wph cH cA cc ccncf co wcel
      cA cc cH wf rmblbrlift.1 cA cc cH cncff syl wph vx cv cA wcel wa vx cv
      cH cfv c2 cexp co vx cv cG cfv cR cC vx cv cF cfv cmul co cmin co c1 cR
      cC vx cv cF cfv cmul co cmul co cmin co cdiv co wph vx vu cA cG cH
      rmblbrlift.2 rmblspec rmblbr.val eqtrd wph vx cA cG cH rmblbr.8
      rmblbrlift.1 rmblbr.9 rmblbr.10 wph vx vu cA cG cH rmblbrlift.2 rmblspec
      wph vx cA cG rmblbr.9 rmblbr.11 rmblnf rmmbhol rmblbr.7 rmblbrlift.3
      rmblx0 wph vx vt cA cC cR cF cH rmblbr.1 rmblbr.2 rmblbr.3 rmblbr.4
      rmblbr.5 rmblbr.6 wph cH cA cc ccncf co wcel cA cc cH wf rmblbrlift.1 cA
      cc cH cncff syl wph vx cv cA wcel wa vx cv cH cfv c2 cexp co vx cv cG
      cfv cR cC vx cv cF cfv cmul co cmin co c1 cR cC vx cv cF cfv cmul co
      cmul co cmin co cdiv co wph vx vu cA cG cH rmblbrlift.2 rmblspec
      rmblbr.val eqtrd wph vx cA cG cH rmblbr.8 rmblbrlift.1 rmblbr.9
      rmblbr.10 wph vx vu cA cG cH rmblbrlift.2 rmblspec wph vx cA cG rmblbr.9
      rmblbr.11 rmblnf rmmbhol rmblxhol wph vx vt cA cC cR cF cH rmblbr.1
      rmblbr.2 rmblbr.3 rmblbr.4 rmblbr.5 rmblbr.6 wph cH cA cc ccncf co wcel
      cA cc cH wf rmblbrlift.1 cA cc cH cncff syl wph vx cv cA wcel wa vx cv
      cH cfv c2 cexp co vx cv cG cfv cR cC vx cv cF cfv cmul co cmin co c1 cR
      cC vx cv cF cfv cmul co cmul co cmin co cdiv co wph vx vu cA cG cH
      rmblbrlift.2 rmblspec rmblbr.val eqtrd rmblxri rmblrex $.
$}

${
  $d u h v z $.
  $d x h v t q u $.
  $d h ph $.
  $d h A $.
  $d h R $.
  $d h C $.
  $d h F $.
  $d u ph $.
  $d u A $.
  $d u R $.
  $d u C $.
  $d u F $.
  $d v ph $.
  $d v A $.
  $d v R $.
  $d v C $.
  $d v F $.
  $d x ph $.
  $d x A $.
  $d x R $.
  $d x C $.
  $d x F $.
  $d t ph $.
  $d t A $.
  $d t R $.
  $d t C $.
  $d t F $.
  $d q A $.
  $d q R $.
  $d q C $.
  $d q F $.
  $d z R $.
  rmblfactor.1 $e |- ( ph -> R e. RR ) $.
  rmblfactor.2 $e |- ( ph -> 0 < R ) $.
  rmblfactor.3 $e |- ( ph -> R < 1 ) $.
  rmblfactor.4 $e |- ( ph -> C e. CC ) $.
  rmblfactor.5 $e |- ( ph -> ( abs ` C ) = 1 ) $.
  rmblfactor.6 $e |- ( ph -> F : A --> ( 0 ( ball ` ( abs o. - ) ) 1 ) ) $.
  rmblfactor.7 $e |- ( ph -> A C_ dom ( CC _D F ) ) $.
  rmblfactor.8 $e |- ( ph -> 0 e. A ) $.
  rmblfactor.9 $e |- ( ph -> ( F ` 0 ) = 0 ) $.
  rmblfactor.10 $e |- ( ph -> -. ( R / C ) e. ran F ) $.
  rmblfactor.11 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmblfactor.12 $e |- ( ph -> ( ( TopOpen ` CCfld ) |`t A ) e. SConn ) $.
  rmblfactor.13 $e |- ( ph -> ( z e. ( CC \ { 0 } ) |-> ( z ^ 2 ) ) e. ( ( (
    TopOpen ` CCfld ) |`t ( CC \ { 0 } ) ) CovMap ( ( TopOpen ` CCfld ) |`t (
    CC \ { 0 } ) ) ) ) $.
  $( Holomorphic Blaschke factorization for an omitted point. Assuming the
    covering property of squaring on the punctured plane, a disk map omitting
    R/C factors through a normalized holomorphic map on the same simply
    connected open source. $)
  rmblfactor $p |- ( ph -> E. q e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m A ) (
    ( q ` 0 ) = 0 /\ A C_ dom ( CC _D q ) /\ ( ( t e. ( 0 ( ball ` ( abs o. -
    ) ) 1 ) |-> ( t x. ( ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) - ( C x. t )
    ) / ( 1 - ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) x. ( C x. t ) ) ) ) ) )
    o. q ) = F ) ) $=
    wph cA cc cc0 csn cdif vh cv wf vu cv vh cv cfv c2 cexp co vu cv vv cA cR
      cC vv cv cF cfv cmul co cmin co c1 cR cC vv cv cF cfv cmul co cmul co
      cmin co cdiv co cmpt cfv wceq vu cA wral wa cc0 vh cv cfv cR csqrt cfv
      wceq wa vh cA cc ccncf co wrex cc0 vq cv cfv cc0 wceq cA cc vq cv cdv co
      cdm wss vt cc0 c1 cabs cmin ccom cbl cfv co vt cv c2 cR csqrt cfv cmul
      co c1 cR caddc co cdiv co cC vt cv cmul co cmin co c1 c2 cR csqrt cfv
      cmul co c1 cR caddc co cdiv co cC vt cv cmul co cmul co cmin co cdiv co
      cmul co cmpt vq cv ccom cF wceq w3a vq cc0 c1 cabs cmin ccom cbl cfv co
      cA cmap co wrex wph vz vv vu cA cC cR vh cF rmblfactor.1 rmblfactor.2
      rmblfactor.3 rmblfactor.4 rmblfactor.5 rmblfactor.6 rmblfactor.7
      rmblfactor.8 rmblfactor.9 rmblfactor.10 rmblfactor.11 rmblfactor.12
      rmblfactor.13 rmblcov wph cA cc cc0 csn cdif vh cv wf vu cv vh cv cfv c2
      cexp co vu cv vv cA cR cC vv cv cF cfv cmul co cmin co c1 cR cC vv cv cF
      cfv cmul co cmul co cmin co cdiv co cmpt cfv wceq vu cA wral wa cc0 vh
      cv cfv cR csqrt cfv wceq wa cc0 vq cv cfv cc0 wceq cA cc vq cv cdv co
      cdm wss vt cc0 c1 cabs cmin ccom cbl cfv co vt cv c2 cR csqrt cfv cmul
      co c1 cR caddc co cdiv co cC vt cv cmul co cmin co c1 c2 cR csqrt cfv
      cmul co c1 cR caddc co cdiv co cC vt cv cmul co cmul co cmin co cdiv co
      cmul co cmpt vq cv ccom cF wceq w3a vq cc0 c1 cabs cmin ccom cbl cfv co
      cA cmap co wrex vh cA cc ccncf co wph vh cv cA cc ccncf co wcel wa cA cc
      cc0 csn cdif vh cv wf vu cv vh cv cfv c2 cexp co vu cv vv cA cR cC vv cv
      cF cfv cmul co cmin co c1 cR cC vv cv cF cfv cmul co cmul co cmin co
      cdiv co cmpt cfv wceq vu cA wral wa cc0 vh cv cfv cR csqrt cfv wceq wa
      cc0 vq cv cfv cc0 wceq cA cc vq cv cdv co cdm wss vt cc0 c1 cabs cmin
      ccom cbl cfv co vt cv c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC
      vt cv cmul co cmin co c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co
      cC vt cv cmul co cmul co cmin co cdiv co cmul co cmpt vq cv ccom cF wceq
      w3a vq cc0 c1 cabs cmin ccom cbl cfv co cA cmap co wrex wph vh cv cA cc
      ccncf co wcel wa cA cc cc0 csn cdif vh cv wf vu cv vh cv cfv c2 cexp co
      vu cv vv cA cR cC vv cv cF cfv cmul co cmin co c1 cR cC vv cv cF cfv
      cmul co cmul co cmin co cdiv co cmpt cfv wceq vu cA wral wa cc0 vh cv
      cfv cR csqrt cfv wceq wa wa vx vu vt cA cC cR cF vv cA cR cC vv cv cF
      cfv cmul co cmin co c1 cR cC vv cv cF cfv cmul co cmul co cmin co cdiv
      co cmpt vh cv vq wph cR cr wcel vh cv cA cc ccncf co wcel cA cc cc0 csn
      cdif vh cv wf vu cv vh cv cfv c2 cexp co vu cv vv cA cR cC vv cv cF cfv
      cmul co cmin co c1 cR cC vv cv cF cfv cmul co cmul co cmin co cdiv co
      cmpt cfv wceq vu cA wral wa cc0 vh cv cfv cR csqrt cfv wceq wa
      rmblfactor.1 ad2antrr wph cc0 cR clt wbr vh cv cA cc ccncf co wcel cA cc
      cc0 csn cdif vh cv wf vu cv vh cv cfv c2 cexp co vu cv vv cA cR cC vv cv
      cF cfv cmul co cmin co c1 cR cC vv cv cF cfv cmul co cmul co cmin co
      cdiv co cmpt cfv wceq vu cA wral wa cc0 vh cv cfv cR csqrt cfv wceq wa
      rmblfactor.2 ad2antrr wph cR c1 clt wbr vh cv cA cc ccncf co wcel cA cc
      cc0 csn cdif vh cv wf vu cv vh cv cfv c2 cexp co vu cv vv cA cR cC vv cv
      cF cfv cmul co cmin co c1 cR cC vv cv cF cfv cmul co cmul co cmin co
      cdiv co cmpt cfv wceq vu cA wral wa cc0 vh cv cfv cR csqrt cfv wceq wa
      rmblfactor.3 ad2antrr wph cC cc wcel vh cv cA cc ccncf co wcel cA cc cc0
      csn cdif vh cv wf vu cv vh cv cfv c2 cexp co vu cv vv cA cR cC vv cv cF
      cfv cmul co cmin co c1 cR cC vv cv cF cfv cmul co cmul co cmin co cdiv
      co cmpt cfv wceq vu cA wral wa cc0 vh cv cfv cR csqrt cfv wceq wa
      rmblfactor.4 ad2antrr wph cC cabs cfv c1 wceq vh cv cA cc ccncf co wcel
      cA cc cc0 csn cdif vh cv wf vu cv vh cv cfv c2 cexp co vu cv vv cA cR cC
      vv cv cF cfv cmul co cmin co c1 cR cC vv cv cF cfv cmul co cmul co cmin
      co cdiv co cmpt cfv wceq vu cA wral wa cc0 vh cv cfv cR csqrt cfv wceq
      wa rmblfactor.5 ad2antrr wph cA cc0 c1 cabs cmin ccom cbl cfv co cF wf
      vh cv cA cc ccncf co wcel cA cc cc0 csn cdif vh cv wf vu cv vh cv cfv c2
      cexp co vu cv vv cA cR cC vv cv cF cfv cmul co cmin co c1 cR cC vv cv cF
      cfv cmul co cmul co cmin co cdiv co cmpt cfv wceq vu cA wral wa cc0 vh
      cv cfv cR csqrt cfv wceq wa rmblfactor.6 ad2antrr wph cc0 cA wcel vh cv
      cA cc ccncf co wcel cA cc cc0 csn cdif vh cv wf vu cv vh cv cfv c2 cexp
      co vu cv vv cA cR cC vv cv cF cfv cmul co cmin co c1 cR cC vv cv cF cfv
      cmul co cmul co cmin co cdiv co cmpt cfv wceq vu cA wral wa cc0 vh cv
      cfv cR csqrt cfv wceq wa rmblfactor.8 ad2antrr wph cA ccnfld ctopn cfv
      wcel vh cv cA cc ccncf co wcel cA cc cc0 csn cdif vh cv wf vu cv vh cv
      cfv c2 cexp co vu cv vv cA cR cC vv cv cF cfv cmul co cmin co c1 cR cC
      vv cv cF cfv cmul co cmul co cmin co cdiv co cmpt cfv wceq vu cA wral wa
      cc0 vh cv cfv cR csqrt cfv wceq wa rmblfactor.11 ad2antrr wph cA cc vv
      cA cR cC vv cv cF cfv cmul co cmin co c1 cR cC vv cv cF cfv cmul co cmul
      co cmin co cdiv co cmpt wf vh cv cA cc ccncf co wcel cA cc cc0 csn cdif
      vh cv wf vu cv vh cv cfv c2 cexp co vu cv vv cA cR cC vv cv cF cfv cmul
      co cmin co c1 cR cC vv cv cF cfv cmul co cmul co cmin co cdiv co cmpt
      cfv wceq vu cA wral wa cc0 vh cv cfv cR csqrt cfv wceq wa wph vv cA cC
      cR cF rmblfactor.1 rmblfactor.2 rmblfactor.3 rmblfactor.4 rmblfactor.5
      rmblfactor.6 rmblradf ad2antrr wph cA cc vv cA cR cC vv cv cF cfv cmul
      co cmin co c1 cR cC vv cv cF cfv cmul co cmul co cmin co cdiv co cmpt
      cdv co cdm wss vh cv cA cc ccncf co wcel cA cc cc0 csn cdif vh cv wf vu
      cv vh cv cfv c2 cexp co vu cv vv cA cR cC vv cv cF cfv cmul co cmin co
      c1 cR cC vv cv cF cfv cmul co cmul co cmin co cdiv co cmpt cfv wceq vu
      cA wral wa cc0 vh cv cfv cR csqrt cfv wceq wa wph vv cA cC cR cF
      rmblfactor.1 rmblfactor.2 rmblfactor.3 rmblfactor.4 rmblfactor.5
      rmblfactor.6 rmblfactor.7 rmblradh ad2antrr wph cc0 vv cA cR cC vv cv cF
      cfv cmul co cmin co c1 cR cC vv cv cF cfv cmul co cmul co cmin co cdiv
      co cmpt crn wcel wn vh cv cA cc ccncf co wcel cA cc cc0 csn cdif vh cv
      wf vu cv vh cv cfv c2 cexp co vu cv vv cA cR cC vv cv cF cfv cmul co
      cmin co c1 cR cC vv cv cF cfv cmul co cmul co cmin co cdiv co cmpt cfv
      wceq vu cA wral wa cc0 vh cv cfv cR csqrt cfv wceq wa wph vv cA cC cR cF
      rmblfactor.1 rmblfactor.2 rmblfactor.3 rmblfactor.4 rmblfactor.5
      rmblfactor.6 rmblfactor.7 rmblfactor.10 rmblradnr ad2antrr wph vh cv cA
      cc ccncf co wcel wa cA cc cc0 csn cdif vh cv wf vu cv vh cv cfv c2 cexp
      co vu cv vv cA cR cC vv cv cF cfv cmul co cmin co c1 cR cC vv cv cF cfv
      cmul co cmul co cmin co cdiv co cmpt cfv wceq vu cA wral wa cc0 vh cv
      cfv cR csqrt cfv wceq wa wa wph vx cv cA wcel vx cv vv cA cR cC vv cv cF
      cfv cmul co cmin co c1 cR cC vv cv cF cfv cmul co cmul co cmin co cdiv
      co cmpt cfv cR cC vx cv cF cfv cmul co cmin co c1 cR cC vx cv cF cfv
      cmul co cmul co cmin co cdiv co wceq wph vh cv cA cc ccncf co wcel cA cc
      cc0 csn cdif vh cv wf vu cv vh cv cfv c2 cexp co vu cv vv cA cR cC vv cv
      cF cfv cmul co cmin co c1 cR cC vv cv cF cfv cmul co cmul co cmin co
      cdiv co cmpt cfv wceq vu cA wral wa cc0 vh cv cfv cR csqrt cfv wceq wa
      simpll wph vx cv cA wcel wa vv cA cC cR cF vx cv wph cR cr wcel vx cv cA
      wcel rmblfactor.1 adantr wph cc0 cR clt wbr vx cv cA wcel rmblfactor.2
      adantr wph cR c1 clt wbr vx cv cA wcel rmblfactor.3 adantr wph cC cc
      wcel vx cv cA wcel rmblfactor.4 adantr wph cC cabs cfv c1 wceq vx cv cA
      wcel rmblfactor.5 adantr wph cA cc0 c1 cabs cmin ccom cbl cfv co cF wf
      vx cv cA wcel rmblfactor.6 adantr wph vx cv cA wcel simpr rmblrv sylan
      wph vh cv cA cc ccncf co wcel cA cc cc0 csn cdif vh cv wf vu cv vh cv
      cfv c2 cexp co vu cv vv cA cR cC vv cv cF cfv cmul co cmin co c1 cR cC
      vv cv cF cfv cmul co cmul co cmin co cdiv co cmpt cfv wceq vu cA wral wa
      cc0 vh cv cfv cR csqrt cfv wceq wa simplr wph vh cv cA cc ccncf co wcel
      wa cA cc cc0 csn cdif vh cv wf vu cv vh cv cfv c2 cexp co vu cv vv cA cR
      cC vv cv cF cfv cmul co cmin co c1 cR cC vv cv cF cfv cmul co cmul co
      cmin co cdiv co cmpt cfv wceq vu cA wral cc0 vh cv cfv cR csqrt cfv wceq
      simprlr wph vh cv cA cc ccncf co wcel wa cA cc cc0 csn cdif vh cv wf vu
      cv vh cv cfv c2 cexp co vu cv vv cA cR cC vv cv cF cfv cmul co cmin co
      c1 cR cC vv cv cF cfv cmul co cmul co cmin co cdiv co cmpt cfv wceq vu
      cA wral wa cc0 vh cv cfv cR csqrt cfv wceq simprr rmblbranch ex
      rexlimdva mpd $.
$}

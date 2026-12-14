${
  $d r A $.
  $d r F $.
  $( Unpack complex-valued holomorphic maps fixing zero. $)
  rmanncel $p |- ( F e. { r e. ( CC ^m A ) | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC
    _D r ) ) } <-> ( F e. ( CC ^m A ) /\ ( ( F ` 0 ) = 0 /\ A C_ dom ( CC _D F
    ) ) ) ) $=
    cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa cc0 cF cfv cc0 wceq
      cA cc cF cdv co cdm wss wa vr cF cc cA cmap co cc0 vr cv cfv cc0 wceq cA
      cc vr cv cdv co cdm wss wa vr cc cA cmap co crab vr cv cF wceq cc0 vr cv
      cfv cc0 wceq cc0 cF cfv cc0 wceq cA cc vr cv cdv co cdm wss cA cc cF cdv
      co cdm wss vr cv cF wceq cc0 vr cv cfv cc0 cF cfv cc0 vr cv cF wceq cc0
      vr cv cF vr cv cF wceq id fveq1d eqeq1d vr cv cF wceq cc vr cv cdv co
      cdm cc cF cdv co cdm cA vr cv cF wceq cc vr cv cdv co cc cF cdv co vr cv
      cF wceq vr cv cF cc cdv vr cv cF wceq id oveq2d dmeqd sseq2d anbi12d cc0
      vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc cA cmap co crab
      eqid elrab2 $.
  rmannc.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmannc.2 $e |- ( ph -> F e. { r e. ( CC ^m A ) | ( ( r ` 0 ) = 0 /\ A C_ dom
    ( CC _D r ) ) } ) $.
  $( A member of the larger family is complex-valued. $)
  rmanncf $p |- ( ph -> F : A --> CC ) $=
    wph cF cc cA cmap co wcel cA cc cF wf wph cF cc cA cmap co wcel cc0 cF cfv
      cc0 wceq cA cc cF cdv co cdm wss wa wph cF cc0 vr cv cfv cc0 wceq cA cc
      vr cv cdv co cdm wss wa vr cc cA cmap co crab wcel cF cc cA cmap co wcel
      cc0 cF cfv cc0 wceq cA cc cF cdv co cdm wss wa wa rmannc.2 cA cF vr
      rmanncel sylib simpld wph cc cA cF cvv ccnfld ctopn cfv cc cvv wcel wph
      cnex a1i rmannc.1 elmapd mpbid $.
  $( A member of the larger family fixes zero. $)
  rmannc0 $p |- ( ph -> ( F ` 0 ) = 0 ) $=
    wph cc0 cF cfv cc0 wceq cA cc cF cdv co cdm wss wph cF cc cA cmap co wcel
      cc0 cF cfv cc0 wceq cA cc cF cdv co cdm wss wa wph cF cc0 vr cv cfv cc0
      wceq cA cc vr cv cdv co cdm wss wa vr cc cA cmap co crab wcel cF cc cA
      cmap co wcel cc0 cF cfv cc0 wceq cA cc cF cdv co cdm wss wa wa rmannc.2
      cA cF vr rmanncel sylib simprd simpld $.
  $( A member of the larger family is holomorphic. $)
  rmanncd $p |- ( ph -> A C_ dom ( CC _D F ) ) $=
    wph cc0 cF cfv cc0 wceq cA cc cF cdv co cdm wss wph cF cc cA cmap co wcel
      cc0 cF cfv cc0 wceq cA cc cF cdv co cdm wss wa wph cF cc0 vr cv cfv cc0
      wceq cA cc vr cv cdv co cdm wss wa vr cc cA cmap co crab wcel cF cc cA
      cmap co wcel cc0 cF cfv cc0 wceq cA cc cF cdv co cdm wss wa wa rmannc.2
      cA cF vr rmanncel sylib simprd simprd $.
$}

${
  rmanpow.1 $e |- ( ph -> Z e. CC ) $.
  rmanpow.2 $e |- ( ph -> N e. NN ) $.
  $( A scaled power is complex-valued. $)
  rmanpowc $p |- ( ph -> ( ( 1 / 2 ) x. ( Z ^ N ) ) e. CC ) $=
    wph c1 c2 cdiv co cZ cN cexp co c1 c2 cdiv co cc wcel wph halfcn a1i wph
      cZ cN rmanpow.1 wph cN rmanpow.2 nnnn0d expcld mulcld $.
  $( Modulus of the scaled power. $)
  rmanpowa $p |- ( ph -> ( abs ` ( ( 1 / 2 ) x. ( Z ^ N ) ) ) = ( ( 1 / 2 ) x.
    ( ( abs ` Z ) ^ N ) ) ) $=
    wph c1 c2 cdiv co cZ cN cexp co cmul co cabs cfv c1 c2 cdiv co cabs cfv cZ
      cN cexp co cabs cfv cmul co c1 c2 cdiv co cZ cabs cfv cN cexp co cmul co
      wph c1 c2 cdiv co cZ cN cexp co c1 c2 cdiv co cc wcel wph halfcn a1i wph
      cZ cN rmanpow.1 wph cN rmanpow.2 nnnn0d expcld absmuld wph c1 c2 cdiv co
      cabs cfv c1 c2 cdiv co cZ cN cexp co cabs cfv cZ cabs cfv cN cexp co
      cmul wph c1 c2 cdiv co c1 c2 cdiv co cr wcel wph halfre a1i cc0 c1 c2
      cdiv co cle wbr wph halfge0 a1i absidd wph cZ cN rmanpow.1 wph cN
      rmanpow.2 nnnn0d absexpd oveq12d eqtrd $.
  rmanpow.3 $e |- ( ph -> ( abs ` Z ) <_ 1 ) $.
  $( A scaled power of a point of the closed disk lies in the open disk. $)
  rmanpowu $p |- ( ph -> ( ( 1 / 2 ) x. ( Z ^ N ) ) e. ( 0 ( ball ` ( abs o. -
    ) ) 1 ) ) $=
    wph c1 c2 cdiv co cZ cN cexp co cmul co cc wcel c1 c2 cdiv co cZ cN cexp
      co cmul co cabs cfv c1 clt wbr c1 c2 cdiv co cZ cN cexp co cmul co cc0
      c1 cabs cmin ccom cbl cfv co wcel wph cN cZ rmanpow.1 rmanpow.2 rmanpowc
      wph c1 c2 cdiv co cZ cN cexp co cmul co cabs cfv c1 c2 cdiv co c1 wph c1
      c2 cdiv co cZ cN cexp co cmul co wph cN cZ rmanpow.1 rmanpow.2 rmanpowc
      abscld c1 c2 cdiv co cr wcel wph halfre a1i wph 1red wph c1 c2 cdiv co
      cZ cN cexp co cmul co cabs cfv c1 c2 cdiv co cZ cabs cfv cN cexp co cmul
      co c1 c2 cdiv co cle wph cN cZ rmanpow.1 rmanpow.2 rmanpowa wph c1 c2
      cdiv co cZ cabs cfv cN cexp co cmul co c1 c2 cdiv co c1 cmul co c1 c2
      cdiv co cle wph cZ cabs cfv cN cexp co c1 c1 c2 cdiv co wph cZ cabs cfv
      cN wph cZ rmanpow.1 abscld wph cN rmanpow.2 nnnn0d reexpcld wph 1red c1
      c2 cdiv co cr wcel wph halfre a1i cc0 c1 c2 cdiv co cle wbr wph halfge0
      a1i wph cZ cabs cfv cr wcel cc0 cZ cabs cfv cle wbr cZ cabs cfv c1 cle
      wbr w3a cN cn0 wcel cZ cabs cfv cN cexp co c1 cle wbr wph cZ cabs cfv cr
      wcel cc0 cZ cabs cfv cle wbr cZ cabs cfv c1 cle wbr wph cZ rmanpow.1
      abscld wph cZ rmanpow.1 absge0d rmanpow.3 3jca wph cN rmanpow.2 nnnn0d
      cZ cabs cfv cN exple1 syl2anc lemul2ad wph c1 c2 cdiv co c1 c2 cdiv co
      cc wcel wph halfcn a1i mulridd breqtrd eqbrtrd c1 c2 cdiv co c1 clt wbr
      wph halflt1 a1i lelttrd c1 c2 cdiv co cZ cN cexp co cmul co rmdkbel
      sylanbrc $.
$}

${
  $d x ph $.
  $d x N $.
  rmanpwd.n $e |- ( ph -> N e. NN ) $.
  $( Every scaled positive integer power is entire. $)
  rmanpwd $p |- ( ph -> CC C_ dom ( CC _D ( x e. CC |-> ( ( 1 / 2 ) x. ( x ^ N
    ) ) ) ) ) $=
    wph cc cc cc vx cc c1 c2 cdiv co vx cv cN cexp co cmul co cmpt cdv co cdm
      cc ssid wph cc vx cc c1 c2 cdiv co vx cv cN cexp co cmul co cmpt cdv co
      cdm vx cc c1 c2 cdiv co cN vx cv cN c1 cmin co cexp co cmul co cmul co
      cmpt cdm cc wph cc vx cc c1 c2 cdiv co vx cv cN cexp co cmul co cmpt cdv
      co vx cc c1 c2 cdiv co cN vx cv cN c1 cmin co cexp co cmul co cmul co
      cmpt wph vx vx cv cN cexp co cN vx cv cN c1 cmin co cexp co cmul co c1
      c2 cdiv co cc cc cc cc cr cc cpr wcel wph cnelprrecn a1i wph vx cv cc
      wcel wa vx cv cN wph vx cv cc wcel simpr wph vx cv cc wcel wa cN wph cN
      cn wcel vx cv cc wcel rmanpwd.n adantr nnnn0d expcld wph vx cv cc wcel
      wa cN vx cv cN c1 cmin co cexp co wph vx cv cc wcel wa cN wph cN cn wcel
      vx cv cc wcel rmanpwd.n adantr nncnd wph vx cv cc wcel wa vx cv cN c1
      cmin co wph vx cv cc wcel simpr wph vx cv cc wcel wa cN cn wcel cN c1
      cmin co cn0 wcel wph cN cn wcel vx cv cc wcel rmanpwd.n adantr cN
      nnm1nn0 syl expcld mulcld wph cN cn wcel cc vx cc vx cv cN cexp co cmpt
      cdv co vx cc cN vx cv cN c1 cmin co cexp co cmul co cmpt wceq rmanpwd.n
      vx cN dvexp syl c1 c2 cdiv co cc wcel wph halfcn a1i dvmptcmul dmeqd wph
      vx vx cc c1 c2 cdiv co cN vx cv cN c1 cmin co cexp co cmul co cmul co
      cmpt cc c1 c2 cdiv co cN vx cv cN c1 cmin co cexp co cmul co cmul co cc
      vx cc c1 c2 cdiv co cN vx cv cN c1 cmin co cexp co cmul co cmul co cmpt
      eqid wph vx cv cc wcel wa c1 c2 cdiv co cN vx cv cN c1 cmin co cexp co
      cmul co c1 c2 cdiv co cc wcel wph vx cv cc wcel wa halfcn a1i wph vx cv
      cc wcel wa cN vx cv cN c1 cmin co cexp co wph vx cv cc wcel wa cN wph cN
      cn wcel vx cv cc wcel rmanpwd.n adantr nncnd wph vx cv cc wcel wa vx cv
      cN c1 cmin co wph vx cv cc wcel simpr wph vx cv cc wcel wa cN cn wcel cN
      c1 cmin co cn0 wcel wph cN cn wcel vx cv cc wcel rmanpwd.n adantr cN
      nnm1nn0 syl expcld mulcld mulcld dmmptd eqtrd sseqtrrid $.
  $( A scaled positive integer power is a complex self-map. $)
  rmanpwf $p |- ( ph -> ( x e. CC |-> ( ( 1 / 2 ) x. ( x ^ N ) ) ) : CC --> CC
    ) $=
    wph vx cc c1 c2 cdiv co vx cv cN cexp co cmul co cc wph vx cv cc wcel wa
      cN vx cv wph vx cv cc wcel simpr wph cN cn wcel vx cv cc wcel rmanpwd.n
      adantr rmanpowc fmpttd $.
$}

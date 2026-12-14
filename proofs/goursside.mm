${
  $d i z $.
  $d i E $.
  $d i F $.
  $d i ph $.
  $d z E $.
  $d z F $.
  $d z ph $.
  rmgourslow.1 $e |- ( ph -> F : NN --> RR+ ) $.
  rmgourslow.2 $e |- ( ( ph /\ i e. NN ) -> E <_ ( F ` i ) ) $.
  $( A pointwise lower bound holds on the entire range. $)
  rmgourslow $p |- ( ph -> A. z e. ran F E <_ z ) $=
    wph cE vz cv cle wbr vz cF crn wph vz cv cF crn wcel wa vi cv cF cfv vz cv
      wceq cE vz cv cle wbr vi cn wph vz cv cF crn wcel wa vz cv cF crn wcel
      vi cv cF cfv vz cv wceq vi cn wrex wph vz cv cF crn wcel simpr wph vz cv
      cF crn wcel vi cv cF cfv vz cv wceq vi cn wrex wb vz cv cF crn wcel wph
      cF cn wfn vz cv cF crn wcel vi cv cF cfv vz cv wceq vi cn wrex wb wph cn
      crp cF rmgourslow.1 ffnd vi cn vz cv cF fvelrnb syl adantr mpbid wph vz
      cv cF crn wcel wa vi cv cn wcel vi cv cF cfv vz cv wceq wa wa cE vi cv
      cF cfv vz cv cle wph vz cv cF crn wcel wa vi cv cn wcel vi cv cF cfv vz
      cv wceq wa wa wph vi cv cn wcel wa cE vi cv cF cfv cle wbr wph vz cv cF
      crn wcel wa vi cv cn wcel vi cv cF cfv vz cv wceq wa wa wph vi cv cn
      wcel wph vz cv cF crn wcel wa wph vi cv cn wcel vi cv cF cfv vz cv wceq
      wa wph vz cv cF crn wcel simpl adantr wph vz cv cF crn wcel wa vi cv cn
      wcel vi cv cF cfv vz cv wceq wa wa vi cv cn wcel vi cv cF cfv vz cv wceq
      wph vz cv cF crn wcel wa vi cv cn wcel vi cv cF cfv vz cv wceq wa simpr
      simpld jca rmgourslow.2 syl wph vz cv cF crn wcel wa vi cv cn wcel vi cv
      cF cfv vz cv wceq wa wa vi cv cn wcel vi cv cF cfv vz cv wceq wph vz cv
      cF crn wcel wa vi cv cn wcel vi cv cF cfv vz cv wceq wa simpr simprd
      breqtrd rexlimddv ralrimiva $.
$}

${
  $d x y z $.
  $d x F $.
  $d x E $.
  $d y F $.
  $d y E $.
  $d z F $.
  $d z E $.
  rmgourshaslow.1 $e |- ( ph -> E e. RR ) $.
  rmgourshaslow.2 $e |- ( ph -> A. z e. ran F E <_ z ) $.
  $( Record existence of a real lower bound. $)
  rmgourshaslow $p |- ( ph -> E. x e. RR A. y e. ran F x <_ y ) $=
    wph vx cv vy cv cle wbr vy cF crn wral cE vy cv cle wbr vy cF crn wral vx
      cE cr vx cv cE wceq vx cv vy cv cle wbr cE vy cv cle wbr vy cF crn vx cv
      cE wceq vx cv cE vy cv cle vx cv cE wceq id breq1d ralbidv
      rmgourshaslow.1 wph cE vz cv cle wbr vz cF crn wral cE vy cv cle wbr vy
      cF crn wral rmgourshaslow.2 cE vz cv cle wbr cE vy cv cle wbr vz vy cF
      crn vz cv vy cv wceq vz cv vy cv cE cle vz cv vy cv wceq id breq2d
      cbvralv sylib rspcedvdw $.
$}

${
  $d x y z i n $.
  $d x F $.
  $d y F $.
  $d z F $.
  $d i F $.
  $d n F $.
  $d x ph $.
  $d y ph $.
  $d z ph $.
  $d i ph $.
  rmgoursdouble.1 $e |- ( ph -> F : NN --> RR+ ) $.
  rmgoursdouble.2 $e |- ( ph -> A. n e. NN ( F ` ( n + 1 ) ) = ( ( F ` n ) / 2
    ) ) $.
  rmgoursdouble.3 $e |- ( ph -> E. x e. RR A. y e. ran F x <_ y ) $.
  rmgoursdouble.4 $e |- ( ph -> inf ( ran F , RR , < ) e. RR ) $.
  $( Because each next term is half the preceding term, twice the infimum is
    still a lower bound. $)
  rmgoursdouble $p |- ( ph -> A. z e. ran F ( inf ( ran F , RR , < ) x. 2 ) <_
    z ) $=
    wph vz vi cF crn cr clt cinf c2 cmul co cF rmgoursdouble.1 wph vi cv cn
      wcel wa cF crn cr clt cinf c2 cmul co vi cv cF cfv cle wbr cF crn cr clt
      cinf vi cv cF cfv c2 cdiv co cle wbr wph vi cv cn wcel wa cF crn cr clt
      cinf vi cv c1 caddc co cF cfv vi cv cF cfv c2 cdiv co cle wph vi cv cn
      wcel wa cF crn cr wss vx cv vy cv cle wbr vy cF crn wral vx cr wrex vi
      cv c1 caddc co cF cfv cF crn wcel cF crn cr clt cinf vi cv c1 caddc co
      cF cfv cle wbr wph vi cv cn wcel wa cF crn crp cr wph vi cv cn wcel wa
      cn crp cF wph cn crp cF wf vi cv cn wcel rmgoursdouble.1 adantr frnd
      rpssre sstrdi wph vx cv vy cv cle wbr vy cF crn wral vx cr wrex vi cv cn
      wcel rmgoursdouble.3 adantr wph vi cv cn wcel wa cn vi cv c1 caddc co cF
      wph vi cv cn wcel wa cn crp cF wph cn crp cF wf vi cv cn wcel
      rmgoursdouble.1 adantr ffnd wph vi cv cn wcel wa vi cv wph vi cv cn wcel
      simpr peano2nnd fnfvelrnd vx vy vi cv c1 caddc co cF cfv cF crn infrelb
      syl3anc wph vi cv cn wcel wa vn cv c1 caddc co cF cfv vn cv cF cfv c2
      cdiv co wceq vi cv c1 caddc co cF cfv vi cv cF cfv c2 cdiv co wceq vn cn
      vi cv vn cv vi cv wceq vn cv c1 caddc co cF cfv vi cv c1 caddc co cF cfv
      vn cv cF cfv c2 cdiv co vi cv cF cfv c2 cdiv co vn cv vi cv wceq vn cv
      c1 caddc co vi cv c1 caddc co cF vn cv vi cv wceq vn cv vi cv c1 caddc
      vn cv vi cv wceq id oveq1d fveq2d vn cv vi cv wceq vn cv cF cfv vi cv cF
      cfv c2 cdiv vn cv vi cv wceq vn cv vi cv cF vn cv vi cv wceq id fveq2d
      oveq1d eqeq12d wph vn cv c1 caddc co cF cfv vn cv cF cfv c2 cdiv co wceq
      vn cn wral vi cv cn wcel rmgoursdouble.2 adantr wph vi cv cn wcel simpr
      rspcdva breqtrd wph vi cv cn wcel wa cF crn cr clt cinf vi cv cF cfv c2
      wph cF crn cr clt cinf cr wcel vi cv cn wcel rmgoursdouble.4 adantr wph
      vi cv cn wcel wa vi cv cF cfv wph vi cv cn wcel wa cn crp vi cv cF wph
      cn crp cF wf vi cv cn wcel rmgoursdouble.1 adantr wph vi cv cn wcel
      simpr ffvelcdmd rpred c2 crp wcel wph vi cv cn wcel wa 2rp a1i lemuldivd
      mpbird rmgourslow $.
$}

${
  $d x y z i n $.
  $d x F $.
  $d x E $.
  $d y F $.
  $d y E $.
  $d z F $.
  $d z E $.
  $d i F $.
  $d i E $.
  $d n F $.
  $d n E $.
  $d x ph $.
  $d y ph $.
  $d z ph $.
  $d i ph $.
  rmgoursnolow.1 $e |- ( ph -> F : NN --> RR+ ) $.
  rmgoursnolow.2 $e |- ( ph -> A. n e. NN ( F ` ( n + 1 ) ) = ( ( F ` n ) / 2
    ) ) $.
  rmgoursnolow.3 $e |- ( ph -> E e. RR+ ) $.
  $( Successive halving is incompatible with a strictly positive lower bound.
    $)
  rmgoursnolow $p |- ( ph -> -. A. z e. ran F E <_ z ) $=
    wph cE vz cv cle wbr vz cF crn wral cF crn cr clt cinf cF crn cr clt cinf
      c2 cdiv co cle wbr wph cE vz cv cle wbr vz cF crn wral wa cF crn cr clt
      cinf c2 cmul co cF crn cr clt cinf cle wbr cF crn cr clt cinf cF crn cr
      clt cinf c2 cdiv co cle wbr wph cE vz cv cle wbr vz cF crn wral wa cF
      crn cr clt cinf c2 cmul co cF crn cr clt cinf cle wbr cF crn cr clt cinf
      c2 cmul co vz cv cle wbr vz cF crn wral wph cE vz cv cle wbr vz cF crn
      wral wa cF crn cr clt cinf c2 cmul co vi cv cle wbr vi cF crn wral cF
      crn cr clt cinf c2 cmul co vz cv cle wbr vz cF crn wral wph cE vz cv cle
      wbr vz cF crn wral wa vx vy vi vn cF wph cn crp cF wf cE vz cv cle wbr
      vz cF crn wral rmgoursnolow.1 adantr wph vn cv c1 caddc co cF cfv vn cv
      cF cfv c2 cdiv co wceq vn cn wral cE vz cv cle wbr vz cF crn wral
      rmgoursnolow.2 adantr wph cE vz cv cle wbr vz cF crn wral wa vx vy vz cE
      cF wph cE vz cv cle wbr vz cF crn wral wa cE wph cE crp wcel cE vz cv
      cle wbr vz cF crn wral rmgoursnolow.3 adantr rpred wph cE vz cv cle wbr
      vz cF crn wral simpr rmgourshaslow wph cE vz cv cle wbr vz cF crn wral
      wa cF crn cr wss cF crn c0 wne vx cv vy cv cle wbr vy cF crn wral vx cr
      wrex w3a cF crn cr clt cinf cr wcel wph cE vz cv cle wbr vz cF crn wral
      wa cF crn cr wss cF crn c0 wne vx cv vy cv cle wbr vy cF crn wral vx cr
      wrex wph cE vz cv cle wbr vz cF crn wral wa cF crn crp cr wph cE vz cv
      cle wbr vz cF crn wral wa cn crp cF wph cn crp cF wf cE vz cv cle wbr vz
      cF crn wral rmgoursnolow.1 adantr frnd rpssre sstrdi wph cE vz cv cle
      wbr vz cF crn wral wa cF crn c1 cF cfv wph cE vz cv cle wbr vz cF crn
      wral wa cn c1 cF wph cE vz cv cle wbr vz cF crn wral wa cn crp cF wph cn
      crp cF wf cE vz cv cle wbr vz cF crn wral rmgoursnolow.1 adantr ffnd c1
      cn wcel wph cE vz cv cle wbr vz cF crn wral wa 1nn a1i fnfvelrnd ne0d
      wph cE vz cv cle wbr vz cF crn wral wa vx vy vz cE cF wph cE vz cv cle
      wbr vz cF crn wral wa cE wph cE crp wcel cE vz cv cle wbr vz cF crn wral
      rmgoursnolow.3 adantr rpred wph cE vz cv cle wbr vz cF crn wral simpr
      rmgourshaslow 3jca vx vy cF crn infrecl syl rmgoursdouble cF crn cr clt
      cinf c2 cmul co vi cv cle wbr cF crn cr clt cinf c2 cmul co vz cv cle
      wbr vi vz cF crn vi cv vz cv wceq vi cv vz cv cF crn cr clt cinf c2 cmul
      co cle vi cv vz cv wceq id breq2d cbvralv sylib wph cE vz cv cle wbr vz
      cF crn wral wa cF crn cr wss cF crn c0 wne vx cv vy cv cle wbr vy cF crn
      wral vx cr wrex w3a cF crn cr clt cinf c2 cmul co cr wcel cF crn cr clt
      cinf c2 cmul co cF crn cr clt cinf cle wbr cF crn cr clt cinf c2 cmul co
      vz cv cle wbr vz cF crn wral wb wph cE vz cv cle wbr vz cF crn wral wa
      cF crn cr wss cF crn c0 wne vx cv vy cv cle wbr vy cF crn wral vx cr
      wrex wph cE vz cv cle wbr vz cF crn wral wa cF crn crp cr wph cE vz cv
      cle wbr vz cF crn wral wa cn crp cF wph cn crp cF wf cE vz cv cle wbr vz
      cF crn wral rmgoursnolow.1 adantr frnd rpssre sstrdi wph cE vz cv cle
      wbr vz cF crn wral wa cF crn c1 cF cfv wph cE vz cv cle wbr vz cF crn
      wral wa cn c1 cF wph cE vz cv cle wbr vz cF crn wral wa cn crp cF wph cn
      crp cF wf cE vz cv cle wbr vz cF crn wral rmgoursnolow.1 adantr ffnd c1
      cn wcel wph cE vz cv cle wbr vz cF crn wral wa 1nn a1i fnfvelrnd ne0d
      wph cE vz cv cle wbr vz cF crn wral wa vx vy vz cE cF wph cE vz cv cle
      wbr vz cF crn wral wa cE wph cE crp wcel cE vz cv cle wbr vz cF crn wral
      rmgoursnolow.3 adantr rpred wph cE vz cv cle wbr vz cF crn wral simpr
      rmgourshaslow 3jca wph cE vz cv cle wbr vz cF crn wral wa cF crn cr clt
      cinf c2 wph cE vz cv cle wbr vz cF crn wral wa cF crn cr wss cF crn c0
      wne vx cv vy cv cle wbr vy cF crn wral vx cr wrex w3a cF crn cr clt cinf
      cr wcel wph cE vz cv cle wbr vz cF crn wral wa cF crn cr wss cF crn c0
      wne vx cv vy cv cle wbr vy cF crn wral vx cr wrex wph cE vz cv cle wbr
      vz cF crn wral wa cF crn crp cr wph cE vz cv cle wbr vz cF crn wral wa
      cn crp cF wph cn crp cF wf cE vz cv cle wbr vz cF crn wral
      rmgoursnolow.1 adantr frnd rpssre sstrdi wph cE vz cv cle wbr vz cF crn
      wral wa cF crn c1 cF cfv wph cE vz cv cle wbr vz cF crn wral wa cn c1 cF
      wph cE vz cv cle wbr vz cF crn wral wa cn crp cF wph cn crp cF wf cE vz
      cv cle wbr vz cF crn wral rmgoursnolow.1 adantr ffnd c1 cn wcel wph cE
      vz cv cle wbr vz cF crn wral wa 1nn a1i fnfvelrnd ne0d wph cE vz cv cle
      wbr vz cF crn wral wa vx vy vz cE cF wph cE vz cv cle wbr vz cF crn wral
      wa cE wph cE crp wcel cE vz cv cle wbr vz cF crn wral rmgoursnolow.3
      adantr rpred wph cE vz cv cle wbr vz cF crn wral simpr rmgourshaslow
      3jca vx vy cF crn infrecl syl wph cE vz cv cle wbr vz cF crn wral wa c2
      c2 crp wcel wph cE vz cv cle wbr vz cF crn wral wa 2rp a1i rpred
      remulcld vx vy vz cF crn cF crn cr clt cinf c2 cmul co infregelb syl2anc
      mpbird wph cE vz cv cle wbr vz cF crn wral wa cF crn cr clt cinf cF crn
      cr clt cinf c2 wph cE vz cv cle wbr vz cF crn wral wa cF crn cr wss cF
      crn c0 wne vx cv vy cv cle wbr vy cF crn wral vx cr wrex w3a cF crn cr
      clt cinf cr wcel wph cE vz cv cle wbr vz cF crn wral wa cF crn cr wss cF
      crn c0 wne vx cv vy cv cle wbr vy cF crn wral vx cr wrex wph cE vz cv
      cle wbr vz cF crn wral wa cF crn crp cr wph cE vz cv cle wbr vz cF crn
      wral wa cn crp cF wph cn crp cF wf cE vz cv cle wbr vz cF crn wral
      rmgoursnolow.1 adantr frnd rpssre sstrdi wph cE vz cv cle wbr vz cF crn
      wral wa cF crn c1 cF cfv wph cE vz cv cle wbr vz cF crn wral wa cn c1 cF
      wph cE vz cv cle wbr vz cF crn wral wa cn crp cF wph cn crp cF wf cE vz
      cv cle wbr vz cF crn wral rmgoursnolow.1 adantr ffnd c1 cn wcel wph cE
      vz cv cle wbr vz cF crn wral wa 1nn a1i fnfvelrnd ne0d wph cE vz cv cle
      wbr vz cF crn wral wa vx vy vz cE cF wph cE vz cv cle wbr vz cF crn wral
      wa cE wph cE crp wcel cE vz cv cle wbr vz cF crn wral rmgoursnolow.3
      adantr rpred wph cE vz cv cle wbr vz cF crn wral simpr rmgourshaslow
      3jca vx vy cF crn infrecl syl wph cE vz cv cle wbr vz cF crn wral wa cF
      crn cr wss cF crn c0 wne vx cv vy cv cle wbr vy cF crn wral vx cr wrex
      w3a cF crn cr clt cinf cr wcel wph cE vz cv cle wbr vz cF crn wral wa cF
      crn cr wss cF crn c0 wne vx cv vy cv cle wbr vy cF crn wral vx cr wrex
      wph cE vz cv cle wbr vz cF crn wral wa cF crn crp cr wph cE vz cv cle
      wbr vz cF crn wral wa cn crp cF wph cn crp cF wf cE vz cv cle wbr vz cF
      crn wral rmgoursnolow.1 adantr frnd rpssre sstrdi wph cE vz cv cle wbr
      vz cF crn wral wa cF crn c1 cF cfv wph cE vz cv cle wbr vz cF crn wral
      wa cn c1 cF wph cE vz cv cle wbr vz cF crn wral wa cn crp cF wph cn crp
      cF wf cE vz cv cle wbr vz cF crn wral rmgoursnolow.1 adantr ffnd c1 cn
      wcel wph cE vz cv cle wbr vz cF crn wral wa 1nn a1i fnfvelrnd ne0d wph
      cE vz cv cle wbr vz cF crn wral wa vx vy vz cE cF wph cE vz cv cle wbr
      vz cF crn wral wa cE wph cE crp wcel cE vz cv cle wbr vz cF crn wral
      rmgoursnolow.3 adantr rpred wph cE vz cv cle wbr vz cF crn wral simpr
      rmgourshaslow 3jca vx vy cF crn infrecl syl c2 crp wcel wph cE vz cv cle
      wbr vz cF crn wral wa 2rp a1i lemuldivd mpbid wph cE vz cv cle wbr vz cF
      crn wral wa cF crn cr clt cinf c2 cdiv co cF crn cr clt cinf clt wbr cF
      crn cr clt cinf cF crn cr clt cinf c2 cdiv co cle wbr wn wph cE vz cv
      cle wbr vz cF crn wral wa cF crn cr clt cinf wph cE vz cv cle wbr vz cF
      crn wral wa cF crn cr clt cinf wph cE vz cv cle wbr vz cF crn wral wa cF
      crn cr wss cF crn c0 wne vx cv vy cv cle wbr vy cF crn wral vx cr wrex
      w3a cF crn cr clt cinf cr wcel wph cE vz cv cle wbr vz cF crn wral wa cF
      crn cr wss cF crn c0 wne vx cv vy cv cle wbr vy cF crn wral vx cr wrex
      wph cE vz cv cle wbr vz cF crn wral wa cF crn crp cr wph cE vz cv cle
      wbr vz cF crn wral wa cn crp cF wph cn crp cF wf cE vz cv cle wbr vz cF
      crn wral rmgoursnolow.1 adantr frnd rpssre sstrdi wph cE vz cv cle wbr
      vz cF crn wral wa cF crn c1 cF cfv wph cE vz cv cle wbr vz cF crn wral
      wa cn c1 cF wph cE vz cv cle wbr vz cF crn wral wa cn crp cF wph cn crp
      cF wf cE vz cv cle wbr vz cF crn wral rmgoursnolow.1 adantr ffnd c1 cn
      wcel wph cE vz cv cle wbr vz cF crn wral wa 1nn a1i fnfvelrnd ne0d wph
      cE vz cv cle wbr vz cF crn wral wa vx vy vz cE cF wph cE vz cv cle wbr
      vz cF crn wral wa cE wph cE crp wcel cE vz cv cle wbr vz cF crn wral
      rmgoursnolow.3 adantr rpred wph cE vz cv cle wbr vz cF crn wral simpr
      rmgourshaslow 3jca vx vy cF crn infrecl syl wph cE vz cv cle wbr vz cF
      crn wral wa cc0 cE cF crn cr clt cinf cc0 cr wcel wph cE vz cv cle wbr
      vz cF crn wral wa 0re a1i wph cE vz cv cle wbr vz cF crn wral wa cE wph
      cE crp wcel cE vz cv cle wbr vz cF crn wral rmgoursnolow.3 adantr rpred
      wph cE vz cv cle wbr vz cF crn wral wa cF crn cr wss cF crn c0 wne vx cv
      vy cv cle wbr vy cF crn wral vx cr wrex w3a cF crn cr clt cinf cr wcel
      wph cE vz cv cle wbr vz cF crn wral wa cF crn cr wss cF crn c0 wne vx cv
      vy cv cle wbr vy cF crn wral vx cr wrex wph cE vz cv cle wbr vz cF crn
      wral wa cF crn crp cr wph cE vz cv cle wbr vz cF crn wral wa cn crp cF
      wph cn crp cF wf cE vz cv cle wbr vz cF crn wral rmgoursnolow.1 adantr
      frnd rpssre sstrdi wph cE vz cv cle wbr vz cF crn wral wa cF crn c1 cF
      cfv wph cE vz cv cle wbr vz cF crn wral wa cn c1 cF wph cE vz cv cle wbr
      vz cF crn wral wa cn crp cF wph cn crp cF wf cE vz cv cle wbr vz cF crn
      wral rmgoursnolow.1 adantr ffnd c1 cn wcel wph cE vz cv cle wbr vz cF
      crn wral wa 1nn a1i fnfvelrnd ne0d wph cE vz cv cle wbr vz cF crn wral
      wa vx vy vz cE cF wph cE vz cv cle wbr vz cF crn wral wa cE wph cE crp
      wcel cE vz cv cle wbr vz cF crn wral rmgoursnolow.3 adantr rpred wph cE
      vz cv cle wbr vz cF crn wral simpr rmgourshaslow 3jca vx vy cF crn
      infrecl syl wph cE vz cv cle wbr vz cF crn wral wa cE wph cE crp wcel cE
      vz cv cle wbr vz cF crn wral rmgoursnolow.3 adantr rpgt0d wph cE vz cv
      cle wbr vz cF crn wral wa cE cF crn cr clt cinf cle wbr cE vz cv cle wbr
      vz cF crn wral wph cE vz cv cle wbr vz cF crn wral simpr wph cE vz cv
      cle wbr vz cF crn wral wa cF crn cr wss cF crn c0 wne vx cv vy cv cle
      wbr vy cF crn wral vx cr wrex w3a cE cr wcel cE cF crn cr clt cinf cle
      wbr cE vz cv cle wbr vz cF crn wral wb wph cE vz cv cle wbr vz cF crn
      wral wa cF crn cr wss cF crn c0 wne vx cv vy cv cle wbr vy cF crn wral
      vx cr wrex wph cE vz cv cle wbr vz cF crn wral wa cF crn crp cr wph cE
      vz cv cle wbr vz cF crn wral wa cn crp cF wph cn crp cF wf cE vz cv cle
      wbr vz cF crn wral rmgoursnolow.1 adantr frnd rpssre sstrdi wph cE vz cv
      cle wbr vz cF crn wral wa cF crn c1 cF cfv wph cE vz cv cle wbr vz cF
      crn wral wa cn c1 cF wph cE vz cv cle wbr vz cF crn wral wa cn crp cF
      wph cn crp cF wf cE vz cv cle wbr vz cF crn wral rmgoursnolow.1 adantr
      ffnd c1 cn wcel wph cE vz cv cle wbr vz cF crn wral wa 1nn a1i fnfvelrnd
      ne0d wph cE vz cv cle wbr vz cF crn wral wa vx vy vz cE cF wph cE vz cv
      cle wbr vz cF crn wral wa cE wph cE crp wcel cE vz cv cle wbr vz cF crn
      wral rmgoursnolow.3 adantr rpred wph cE vz cv cle wbr vz cF crn wral
      simpr rmgourshaslow 3jca wph cE vz cv cle wbr vz cF crn wral wa cE wph
      cE crp wcel cE vz cv cle wbr vz cF crn wral rmgoursnolow.3 adantr rpred
      vx vy vz cF crn cE infregelb syl2anc mpbird ltletrd elrpd rphalfltd wph
      cE vz cv cle wbr vz cF crn wral wa cF crn cr clt cinf c2 cdiv co cF crn
      cr clt cinf wph cE vz cv cle wbr vz cF crn wral wa cF crn cr clt cinf c2
      cdiv co wph cE vz cv cle wbr vz cF crn wral wa cF crn cr clt cinf c2 wph
      cE vz cv cle wbr vz cF crn wral wa cF crn cr clt cinf wph cE vz cv cle
      wbr vz cF crn wral wa cF crn cr wss cF crn c0 wne vx cv vy cv cle wbr vy
      cF crn wral vx cr wrex w3a cF crn cr clt cinf cr wcel wph cE vz cv cle
      wbr vz cF crn wral wa cF crn cr wss cF crn c0 wne vx cv vy cv cle wbr vy
      cF crn wral vx cr wrex wph cE vz cv cle wbr vz cF crn wral wa cF crn crp
      cr wph cE vz cv cle wbr vz cF crn wral wa cn crp cF wph cn crp cF wf cE
      vz cv cle wbr vz cF crn wral rmgoursnolow.1 adantr frnd rpssre sstrdi
      wph cE vz cv cle wbr vz cF crn wral wa cF crn c1 cF cfv wph cE vz cv cle
      wbr vz cF crn wral wa cn c1 cF wph cE vz cv cle wbr vz cF crn wral wa cn
      crp cF wph cn crp cF wf cE vz cv cle wbr vz cF crn wral rmgoursnolow.1
      adantr ffnd c1 cn wcel wph cE vz cv cle wbr vz cF crn wral wa 1nn a1i
      fnfvelrnd ne0d wph cE vz cv cle wbr vz cF crn wral wa vx vy vz cE cF wph
      cE vz cv cle wbr vz cF crn wral wa cE wph cE crp wcel cE vz cv cle wbr
      vz cF crn wral rmgoursnolow.3 adantr rpred wph cE vz cv cle wbr vz cF
      crn wral simpr rmgourshaslow 3jca vx vy cF crn infrecl syl wph cE vz cv
      cle wbr vz cF crn wral wa cc0 cE cF crn cr clt cinf cc0 cr wcel wph cE
      vz cv cle wbr vz cF crn wral wa 0re a1i wph cE vz cv cle wbr vz cF crn
      wral wa cE wph cE crp wcel cE vz cv cle wbr vz cF crn wral
      rmgoursnolow.3 adantr rpred wph cE vz cv cle wbr vz cF crn wral wa cF
      crn cr wss cF crn c0 wne vx cv vy cv cle wbr vy cF crn wral vx cr wrex
      w3a cF crn cr clt cinf cr wcel wph cE vz cv cle wbr vz cF crn wral wa cF
      crn cr wss cF crn c0 wne vx cv vy cv cle wbr vy cF crn wral vx cr wrex
      wph cE vz cv cle wbr vz cF crn wral wa cF crn crp cr wph cE vz cv cle
      wbr vz cF crn wral wa cn crp cF wph cn crp cF wf cE vz cv cle wbr vz cF
      crn wral rmgoursnolow.1 adantr frnd rpssre sstrdi wph cE vz cv cle wbr
      vz cF crn wral wa cF crn c1 cF cfv wph cE vz cv cle wbr vz cF crn wral
      wa cn c1 cF wph cE vz cv cle wbr vz cF crn wral wa cn crp cF wph cn crp
      cF wf cE vz cv cle wbr vz cF crn wral rmgoursnolow.1 adantr ffnd c1 cn
      wcel wph cE vz cv cle wbr vz cF crn wral wa 1nn a1i fnfvelrnd ne0d wph
      cE vz cv cle wbr vz cF crn wral wa vx vy vz cE cF wph cE vz cv cle wbr
      vz cF crn wral wa cE wph cE crp wcel cE vz cv cle wbr vz cF crn wral
      rmgoursnolow.3 adantr rpred wph cE vz cv cle wbr vz cF crn wral simpr
      rmgourshaslow 3jca vx vy cF crn infrecl syl wph cE vz cv cle wbr vz cF
      crn wral wa cE wph cE crp wcel cE vz cv cle wbr vz cF crn wral
      rmgoursnolow.3 adantr rpgt0d wph cE vz cv cle wbr vz cF crn wral wa cE
      cF crn cr clt cinf cle wbr cE vz cv cle wbr vz cF crn wral wph cE vz cv
      cle wbr vz cF crn wral simpr wph cE vz cv cle wbr vz cF crn wral wa cF
      crn cr wss cF crn c0 wne vx cv vy cv cle wbr vy cF crn wral vx cr wrex
      w3a cE cr wcel cE cF crn cr clt cinf cle wbr cE vz cv cle wbr vz cF crn
      wral wb wph cE vz cv cle wbr vz cF crn wral wa cF crn cr wss cF crn c0
      wne vx cv vy cv cle wbr vy cF crn wral vx cr wrex wph cE vz cv cle wbr
      vz cF crn wral wa cF crn crp cr wph cE vz cv cle wbr vz cF crn wral wa
      cn crp cF wph cn crp cF wf cE vz cv cle wbr vz cF crn wral
      rmgoursnolow.1 adantr frnd rpssre sstrdi wph cE vz cv cle wbr vz cF crn
      wral wa cF crn c1 cF cfv wph cE vz cv cle wbr vz cF crn wral wa cn c1 cF
      wph cE vz cv cle wbr vz cF crn wral wa cn crp cF wph cn crp cF wf cE vz
      cv cle wbr vz cF crn wral rmgoursnolow.1 adantr ffnd c1 cn wcel wph cE
      vz cv cle wbr vz cF crn wral wa 1nn a1i fnfvelrnd ne0d wph cE vz cv cle
      wbr vz cF crn wral wa vx vy vz cE cF wph cE vz cv cle wbr vz cF crn wral
      wa cE wph cE crp wcel cE vz cv cle wbr vz cF crn wral rmgoursnolow.3
      adantr rpred wph cE vz cv cle wbr vz cF crn wral simpr rmgourshaslow
      3jca wph cE vz cv cle wbr vz cF crn wral wa cE wph cE crp wcel cE vz cv
      cle wbr vz cF crn wral rmgoursnolow.3 adantr rpred vx vy vz cF crn cE
      infregelb syl2anc mpbird ltletrd elrpd c2 crp wcel wph cE vz cv cle wbr
      vz cF crn wral wa 2rp a1i rpdivcld rpred wph cE vz cv cle wbr vz cF crn
      wral wa cF crn cr wss cF crn c0 wne vx cv vy cv cle wbr vy cF crn wral
      vx cr wrex w3a cF crn cr clt cinf cr wcel wph cE vz cv cle wbr vz cF crn
      wral wa cF crn cr wss cF crn c0 wne vx cv vy cv cle wbr vy cF crn wral
      vx cr wrex wph cE vz cv cle wbr vz cF crn wral wa cF crn crp cr wph cE
      vz cv cle wbr vz cF crn wral wa cn crp cF wph cn crp cF wf cE vz cv cle
      wbr vz cF crn wral rmgoursnolow.1 adantr frnd rpssre sstrdi wph cE vz cv
      cle wbr vz cF crn wral wa cF crn c1 cF cfv wph cE vz cv cle wbr vz cF
      crn wral wa cn c1 cF wph cE vz cv cle wbr vz cF crn wral wa cn crp cF
      wph cn crp cF wf cE vz cv cle wbr vz cF crn wral rmgoursnolow.1 adantr
      ffnd c1 cn wcel wph cE vz cv cle wbr vz cF crn wral wa 1nn a1i fnfvelrnd
      ne0d wph cE vz cv cle wbr vz cF crn wral wa vx vy vz cE cF wph cE vz cv
      cle wbr vz cF crn wral wa cE wph cE crp wcel cE vz cv cle wbr vz cF crn
      wral rmgoursnolow.3 adantr rpred wph cE vz cv cle wbr vz cF crn wral
      simpr rmgourshaslow 3jca vx vy cF crn infrecl syl ltnled mpbid pm2.65da
      $.
$}

${
  $d i n z $.
  $d i F $.
  $d i E $.
  $d n F $.
  $d n E $.
  $d z F $.
  $d z E $.
  $d i ph $.
  $d z ph $.
  rmgoursshort.1 $e |- ( ph -> F : NN --> RR+ ) $.
  rmgoursshort.2 $e |- ( ph -> A. n e. NN ( F ` ( n + 1 ) ) = ( ( F ` n ) / 2
    ) ) $.
  rmgoursshort.3 $e |- ( ph -> E e. RR+ ) $.
  $( An infinite sequence of positive sides obtained by halving has a member
    below every prescribed positive tolerance. $)
  rmgoursshort $p |- ( ph -> E. n e. NN ( F ` n ) < E ) $=
    wph vn cv cF cfv cE clt wbr vn cn wrex wph vn cv cF cfv cE clt wbr vn cn
      wrex wn cE vz cv cle wbr vz cF crn wral wph vn cv cF cfv cE clt wbr vn
      cn wrex wn wa vz vi cE cF wph cn crp cF wf vn cv cF cfv cE clt wbr vn cn
      wrex wn rmgoursshort.1 adantr wph vn cv cF cfv cE clt wbr vn cn wrex wn
      wa vi cv cn wcel wa cE vi cv cF cfv wph vn cv cF cfv cE clt wbr vn cn
      wrex wn wa vi cv cn wcel wa cE wph vn cv cF cfv cE clt wbr vn cn wrex wn
      wa cE crp wcel vi cv cn wcel wph cE crp wcel vn cv cF cfv cE clt wbr vn
      cn wrex wn rmgoursshort.3 adantr adantr rpred wph vn cv cF cfv cE clt
      wbr vn cn wrex wn wa vi cv cn wcel wa vi cv cF cfv wph vn cv cF cfv cE
      clt wbr vn cn wrex wn wa vi cv cn wcel wa cn crp vi cv cF wph vn cv cF
      cfv cE clt wbr vn cn wrex wn wa cn crp cF wf vi cv cn wcel wph cn crp cF
      wf vn cv cF cfv cE clt wbr vn cn wrex wn rmgoursshort.1 adantr adantr
      wph vn cv cF cfv cE clt wbr vn cn wrex wn wa vi cv cn wcel simpr
      ffvelcdmd rpred wph vn cv cF cfv cE clt wbr vn cn wrex wn wa vi cv cn
      wcel wa vi cv cF cfv cE clt wbr vn cv cF cfv cE clt wbr vn cn wrex wph
      vn cv cF cfv cE clt wbr vn cn wrex wn wa vn cv cF cfv cE clt wbr vn cn
      wrex wn vi cv cn wcel wph vn cv cF cfv cE clt wbr vn cn wrex wn simpr
      adantr wph vn cv cF cfv cE clt wbr vn cn wrex wn wa vi cv cn wcel wa vi
      cv cF cfv cE clt wbr vn cv cF cfv cE clt wbr vn cn wrex wph vn cv cF cfv
      cE clt wbr vn cn wrex wn wa vi cv cn wcel wa vi cv cF cfv cE clt wbr wa
      vi cv cn wcel vi cv cF cfv cE clt wbr wa vn cv cF cfv cE clt wbr vn cn
      wrex wph vn cv cF cfv cE clt wbr vn cn wrex wn wa vi cv cn wcel wa vi cv
      cF cfv cE clt wbr wa vi cv cn wcel vi cv cF cfv cE clt wbr wph vn cv cF
      cfv cE clt wbr vn cn wrex wn wa vi cv cn wcel wa vi cv cn wcel vi cv cF
      cfv cE clt wbr wph vn cv cF cfv cE clt wbr vn cn wrex wn wa vi cv cn
      wcel simpr adantr wph vn cv cF cfv cE clt wbr vn cn wrex wn wa vi cv cn
      wcel wa vi cv cF cfv cE clt wbr simpr jca vn cv cF cfv cE clt wbr vi cv
      cF cfv cE clt wbr vn vi cv cn vn cv vi cv wceq vn cv cF cfv vi cv cF cfv
      cE clt vn cv vi cv wceq vn cv vi cv cF vn cv vi cv wceq id fveq2d breq1d
      rspcev syl ex mtod nltled rmgourslow wph cE vz cv cle wbr vz cF crn wral
      wn vn cv cF cfv cE clt wbr vn cn wrex wn wph vz vn cE cF rmgoursshort.1
      rmgoursshort.2 rmgoursshort.3 rmgoursnolow adantr pm2.65da notnotrd $.
$}

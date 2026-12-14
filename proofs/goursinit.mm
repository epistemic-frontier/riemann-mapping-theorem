${
  rmgourstype.1 $e |- ( ph -> T e. ( ( ( RR X. RR ) X. RR+ ) i^i W ) ) $.
  $( A square has real lower coordinates and strictly positive side length. $)
  rmgourstype $p |- ( ph -> ( ( 1st ` ( 1st ` T ) ) e. RR /\ ( 2nd ` ( 1st ` T
    ) ) e. RR /\ ( 2nd ` T ) e. RR+ ) ) $=
    wph cT c1st cfv c1st cfv cr wcel cT c1st cfv c2nd cfv cr wcel cT c2nd cfv
      crp wcel wph cT c1st cfv cr cr cxp wcel cT c1st cfv c1st cfv cr wcel wph
      cT cr cr cxp crp cxp wcel cT c1st cfv cr cr cxp wcel wph cr cr cxp crp
      cxp cW cT rmgourstype.1 elin1d cT cr cr cxp crp xp1st syl cT c1st cfv cr
      cr xp1st syl wph cT c1st cfv cr cr cxp wcel cT c1st cfv c2nd cfv cr wcel
      wph cT cr cr cxp crp cxp wcel cT c1st cfv cr cr cxp wcel wph cr cr cxp
      crp cxp cW cT rmgourstype.1 elin1d cT cr cr cxp crp xp1st syl cT c1st
      cfv cr cr xp2nd syl wph cT cr cr cxp crp cxp wcel cT c2nd cfv crp wcel
      wph cr cr cxp crp cxp cW cT rmgourstype.1 elin1d cT cr cr cxp crp xp2nd
      syl 3jca $.
  $( Recover a bad square from its three coordinate functions. $)
  rmgoursbad $p |- ( ph -> <. ( 1st ` ( 1st ` T ) ) , ( 2nd ` ( 1st ` T ) ) ,
    ( 2nd ` T ) >. e. W ) $=
    wph cT c1st cfv c1st cfv cT c1st cfv c2nd cfv cT c2nd cfv cotp cT c1st cfv
      c1st cfv cT c1st cfv c2nd cfv cop cT c2nd cfv cop cW cT c1st cfv c1st
      cfv cT c1st cfv c2nd cfv cT c2nd cfv df-ot wph cT cT c1st cfv c1st cfv
      cT c1st cfv c2nd cfv cop cT c2nd cfv cop cW wph cT cT c1st cfv cT c2nd
      cfv cop cT c1st cfv c1st cfv cT c1st cfv c2nd cfv cop cT c2nd cfv cop
      wph cT cT c1st cfv cT c2nd cfv cop wceq cT c1st cfv cr cr cxp wcel cT
      c2nd cfv crp wcel wa wph cT cr cr cxp crp cxp wcel cT cT c1st cfv cT
      c2nd cfv cop wceq cT c1st cfv cr cr cxp wcel cT c2nd cfv crp wcel wa wa
      wph cr cr cxp crp cxp cW cT rmgourstype.1 elin1d cT cr cr cxp crp elxp6
      sylib simpld wph cT c1st cfv cT c1st cfv c1st cfv cT c1st cfv c2nd cfv
      cop cT c2nd cfv wph cT c1st cfv cT c1st cfv c1st cfv cT c1st cfv c2nd
      cfv cop wceq cT c1st cfv c1st cfv cr wcel cT c1st cfv c2nd cfv cr wcel
      wa wph cT c1st cfv cr cr cxp wcel cT c1st cfv cT c1st cfv c1st cfv cT
      c1st cfv c2nd cfv cop wceq cT c1st cfv c1st cfv cr wcel cT c1st cfv c2nd
      cfv cr wcel wa wa wph cT cr cr cxp crp cxp wcel cT c1st cfv cr cr cxp
      wcel wph cr cr cxp crp cxp cW cT rmgourstype.1 elin1d cT cr cr cxp crp
      xp1st syl cT c1st cfv cr cr elxp6 sylib simpld opeq1d eqtrd wph cr cr
      cxp crp cxp cW cT rmgourstype.1 elin2d eqeltrrd eqeltrid $.
$}

${
  rmgoursenter.1 $e |- ( ph -> X e. RR ) $.
  rmgoursenter.2 $e |- ( ph -> Y e. RR ) $.
  rmgoursenter.3 $e |- ( ph -> R e. RR+ ) $.
  rmgoursenter.4 $e |- ( ph -> <. X , Y , R >. e. W ) $.
  $( Restrict the predicate to valid triples. $)
  rmgoursenter $p |- ( ph -> <. X , Y , R >. e. ( ( ( RR X. RR ) X. RR+ ) i^i
    W ) ) $=
    wph cr cr cxp crp cxp cW cX cY cR cotp wph cX cY cR cotp cr cr cxp crp cxp
      wcel cX cr wcel cY cr wcel cR crp wcel w3a wph cX cr wcel cY cr wcel cR
      crp wcel rmgoursenter.1 rmgoursenter.2 rmgoursenter.3 3jca cX cY cR cotp
      cr cr cxp crp cxp wcel cX cr wcel cY cr wcel cR crp wcel w3a wb wph cX
      cY cR cr cr crp otelxp a1i mpbird rmgoursenter.4 elind $.
$}

${
  $d x y r $.
  $d x W $.
  $d y W $.
  $d r W $.
  rmgoursstart.1 $e |- ( ph -> E. x e. RR E. y e. RR E. r e. RR+ <. x , y , r
    >. e. W ) $.
  $( Existence of a bad square makes the restricted set nonempty. $)
  rmgoursstart $p |- ( ph -> ( ( ( RR X. RR ) X. RR+ ) i^i W ) =/= (/) ) $=
    wph vx cv vy cv vr cv cotp cW wcel vr crp wrex vy cr wrex vx cr wrex cr cr
      cxp crp cxp cW cin c0 wne rmgoursstart.1 vx cv vy cv vr cv cotp cW wcel
      vr crp wrex vy cr wrex cr cr cxp crp cxp cW cin c0 wne vx cr vx cv cr
      wcel vx cv vy cv vr cv cotp cW wcel vr crp wrex cr cr cxp crp cxp cW cin
      c0 wne vy cr vx cv cr wcel vy cv cr wcel wa vx cv vy cv vr cv cotp cW
      wcel cr cr cxp crp cxp cW cin c0 wne vr crp vx cv cr wcel vy cv cr wcel
      wa vr cv crp wcel wa vx cv vy cv vr cv cotp cW wcel wa cr cr cxp crp cxp
      cW cin vx cv vy cv vr cv cotp vx cv cr wcel vy cv cr wcel wa vr cv crp
      wcel wa vx cv vy cv vr cv cotp cW wcel wa vr cv cW vx cv vy cv vx cv cr
      wcel vy cv cr wcel wa vr cv crp wcel wa vx cv cr wcel vx cv vy cv vr cv
      cotp cW wcel vx cv cr wcel vy cv cr wcel wa vx cv cr wcel vr cv crp wcel
      vx cv cr wcel vy cv cr wcel simpl adantr adantr vx cv cr wcel vy cv cr
      wcel wa vr cv crp wcel wa vy cv cr wcel vx cv vy cv vr cv cotp cW wcel
      vx cv cr wcel vy cv cr wcel wa vy cv cr wcel vr cv crp wcel vx cv cr
      wcel vy cv cr wcel simpr adantr adantr vx cv cr wcel vy cv cr wcel wa vr
      cv crp wcel wa vr cv crp wcel vx cv vy cv vr cv cotp cW wcel vx cv cr
      wcel vy cv cr wcel wa vr cv crp wcel simpr adantr vx cv cr wcel vy cv cr
      wcel wa vr cv crp wcel wa vx cv vy cv vr cv cotp cW wcel simpr
      rmgoursenter ne0d rexlimdva2 rexlimdva rexlimiv syl $.
$}

${
  rmgoursshift.1 $e |- ( ph -> X e. RR ) $.
  rmgoursshift.2 $e |- ( ph -> R e. RR+ ) $.
  rmgoursshift.3 $e |- ( ph -> ( U = X \/ U = ( X + ( R / 2 ) ) ) ) $.
  $( Each of the two new lower endpoints is real. $)
  rmgoursshift $p |- ( ph -> U e. RR ) $=
    wph cU cX wceq cU cX cR c2 cdiv co caddc co wceq wo cU cr wcel
      rmgoursshift.3 wph cU cX wceq cU cr wcel cU cX cR c2 cdiv co caddc co
      wceq wph cU cX wceq cU cr wcel wph cU cX wceq wa cU cX cr wph cU cX wceq
      simpr wph cX cr wcel cU cX wceq rmgoursshift.1 adantr eqeltrd ex wph cU
      cX cR c2 cdiv co caddc co wceq cU cr wcel wph cU cX cR c2 cdiv co caddc
      co wceq wa cU cX cR c2 cdiv co caddc co cr wph cU cX cR c2 cdiv co caddc
      co wceq simpr wph cX cR c2 cdiv co caddc co cr wcel cU cX cR c2 cdiv co
      caddc co wceq wph cX cR c2 cdiv co rmgoursshift.1 wph cR c2 cdiv co wph
      cR c2 rmgoursshift.2 c2 crp wcel wph 2rp a1i rpdivcld rpred readdcld
      adantr eqeltrd ex jaod mpd $.
  $( Either half of a closed interval lies between the original endpoints. $)
  rmgoursinner $p |- ( ph -> ( X <_ U /\ ( U + ( R / 2 ) ) <_ ( X + R ) ) ) $=
    wph cX cU cle wbr cU cR c2 cdiv co caddc co cX cR caddc co cle wbr wph cU
      cX wceq cU cX cR c2 cdiv co caddc co wceq wo cX cU cle wbr
      rmgoursshift.3 wph cU cX wceq cX cU cle wbr cU cX cR c2 cdiv co caddc co
      wceq wph cU cX wceq cX cU cle wbr wph cU cX wceq wa cX cX cU cle wph cX
      cX cle wbr cU cX wceq wph cX rmgoursshift.1 leidd adantr wph cU cX wceq
      simpr breqtrrd ex wph cU cX cR c2 cdiv co caddc co wceq cX cU cle wbr
      wph cU cX cR c2 cdiv co caddc co wceq wa cX cX cR c2 cdiv co caddc co cU
      cle wph cX cX cR c2 cdiv co caddc co cle wbr cU cX cR c2 cdiv co caddc
      co wceq wph cX cX cR c2 cdiv co caddc co rmgoursshift.1 wph cX cR c2
      cdiv co rmgoursshift.1 wph cR c2 cdiv co wph cR c2 rmgoursshift.2 c2 crp
      wcel wph 2rp a1i rpdivcld rpred readdcld wph cX cR c2 cdiv co
      rmgoursshift.1 wph cR c2 rmgoursshift.2 c2 crp wcel wph 2rp a1i rpdivcld
      ltaddrpd ltled adantr wph cU cX cR c2 cdiv co caddc co wceq simpr
      breqtrrd ex jaod mpd wph cU cX wceq cU cX cR c2 cdiv co caddc co wceq wo
      cU cR c2 cdiv co caddc co cX cR caddc co cle wbr rmgoursshift.3 wph cU
      cX wceq cU cR c2 cdiv co caddc co cX cR caddc co cle wbr cU cX cR c2
      cdiv co caddc co wceq wph cU cX wceq cU cR c2 cdiv co caddc co cX cR
      caddc co cle wbr wph cU cX wceq wa cU cR c2 cdiv co caddc co cX cR c2
      cdiv co caddc co cX cR caddc co cle wph cU cX wceq wa cU cX cR c2 cdiv
      co caddc wph cU cX wceq simpr oveq1d wph cX cR c2 cdiv co caddc co cX cR
      caddc co cle wbr cU cX wceq wph cR c2 cdiv co cR cle wbr cX cR c2 cdiv
      co caddc co cX cR caddc co cle wbr wph cR c2 cdiv co cR wph cR c2 cdiv
      co wph cR c2 rmgoursshift.2 c2 crp wcel wph 2rp a1i rpdivcld rpred wph
      cR rmgoursshift.2 rpred wph cR rmgoursshift.2 rphalfltd ltled wph cR c2
      cdiv co cR cX wph cR c2 cdiv co wph cR c2 rmgoursshift.2 c2 crp wcel wph
      2rp a1i rpdivcld rpred wph cR rmgoursshift.2 rpred rmgoursshift.1
      leadd2d mpbid adantr eqbrtrd ex wph cU cX cR c2 cdiv co caddc co wceq cU
      cR c2 cdiv co caddc co cX cR caddc co cle wbr wph cU cX cR c2 cdiv co
      caddc co wceq wa cU cR c2 cdiv co caddc co cX cR c2 cdiv co caddc co cR
      c2 cdiv co caddc co cX cR caddc co cle wph cU cX cR c2 cdiv co caddc co
      wceq wa cU cX cR c2 cdiv co caddc co cR c2 cdiv co caddc wph cU cX cR c2
      cdiv co caddc co wceq simpr oveq1d wph cX cR c2 cdiv co caddc co cR c2
      cdiv co caddc co cX cR caddc co cle wbr cU cX cR c2 cdiv co caddc co
      wceq wph cX cR c2 cdiv co caddc co cR c2 cdiv co caddc co cX cR caddc co
      cX cR caddc co cle wph cX cR c2 cdiv co caddc co cR c2 cdiv co caddc co
      cX cR c2 cdiv co cR c2 cdiv co caddc co caddc co cX cR caddc co wph cX
      cR c2 cdiv co cR c2 cdiv co wph cX rmgoursshift.1 recnd wph cR c2 cdiv
      co wph cR c2 cdiv co wph cR c2 rmgoursshift.2 c2 crp wcel wph 2rp a1i
      rpdivcld rpred recnd wph cR c2 cdiv co wph cR c2 cdiv co wph cR c2
      rmgoursshift.2 c2 crp wcel wph 2rp a1i rpdivcld rpred recnd addassd wph
      cR c2 cdiv co cR c2 cdiv co caddc co cR cX caddc wph cR wph cR
      rmgoursshift.2 rpcnd 2halvesd oveq2d eqtrd wph cX cR caddc co wph cX cR
      rmgoursshift.1 wph cR rmgoursshift.2 rpred readdcld leidd eqbrtrd adantr
      eqbrtrd ex jaod mpd jca $.
$}

${
  $d u T $.
  $d u U $.
  $d u V $.
  $d u W $.
  rmgourspick.1 $e |- ( ph -> ( 1st ` ( 1st ` T ) ) e. RR ) $.
  rmgourspick.2 $e |- ( ph -> ( 2nd ` ( 1st ` T ) ) e. RR ) $.
  rmgourspick.3 $e |- ( ph -> ( 2nd ` T ) e. RR+ ) $.
  rmgourspick.4 $e |- ( ph -> ( U = ( 1st ` ( 1st ` T ) ) \/ U = ( ( 1st ` (
    1st ` T ) ) + ( ( 2nd ` T ) / 2 ) ) ) ) $.
  rmgourspick.5 $e |- ( ph -> ( V = ( 2nd ` ( 1st ` T ) ) \/ V = ( ( 2nd ` (
    1st ` T ) ) + ( ( 2nd ` T ) / 2 ) ) ) ) $.
  rmgourspick.6 $e |- ( ph -> <. U , V , ( ( 2nd ` T ) / 2 ) >. e. W ) $.
  $( A bad dyadic child gives a nested bad square with exactly half the
    previous side. $)
  rmgourspick $p |- ( ph -> E. u e. ( ( ( RR X. RR ) X. RR+ ) i^i W ) ( ( 2nd
    ` u ) = ( ( 2nd ` T ) / 2 ) /\ ( ( 1st ` ( 1st ` T ) ) <_ ( 1st ` ( 1st `
    u ) ) /\ ( ( 1st ` ( 1st ` u ) ) + ( 2nd ` u ) ) <_ ( ( 1st ` ( 1st ` T )
    ) + ( 2nd ` T ) ) ) /\ ( ( 2nd ` ( 1st ` T ) ) <_ ( 2nd ` ( 1st ` u ) ) /\
    ( ( 2nd ` ( 1st ` u ) ) + ( 2nd ` u ) ) <_ ( ( 2nd ` ( 1st ` T ) ) + ( 2nd
    ` T ) ) ) ) ) $=
    wph vu cv c2nd cfv cT c2nd cfv c2 cdiv co wceq cT c1st cfv c1st cfv vu cv
      c1st cfv c1st cfv cle wbr vu cv c1st cfv c1st cfv vu cv c2nd cfv caddc
      co cT c1st cfv c1st cfv cT c2nd cfv caddc co cle wbr wa cT c1st cfv c2nd
      cfv vu cv c1st cfv c2nd cfv cle wbr vu cv c1st cfv c2nd cfv vu cv c2nd
      cfv caddc co cT c1st cfv c2nd cfv cT c2nd cfv caddc co cle wbr wa w3a cU
      cV cT c2nd cfv c2 cdiv co cotp c2nd cfv cT c2nd cfv c2 cdiv co wceq cT
      c1st cfv c1st cfv cU cV cT c2nd cfv c2 cdiv co cotp c1st cfv c1st cfv
      cle wbr cU cV cT c2nd cfv c2 cdiv co cotp c1st cfv c1st cfv cU cV cT
      c2nd cfv c2 cdiv co cotp c2nd cfv caddc co cT c1st cfv c1st cfv cT c2nd
      cfv caddc co cle wbr wa cT c1st cfv c2nd cfv cU cV cT c2nd cfv c2 cdiv
      co cotp c1st cfv c2nd cfv cle wbr cU cV cT c2nd cfv c2 cdiv co cotp c1st
      cfv c2nd cfv cU cV cT c2nd cfv c2 cdiv co cotp c2nd cfv caddc co cT c1st
      cfv c2nd cfv cT c2nd cfv caddc co cle wbr wa w3a vu cU cV cT c2nd cfv c2
      cdiv co cotp cr cr cxp crp cxp cW cin vu cv cU cV cT c2nd cfv c2 cdiv co
      cotp wceq vu cv c2nd cfv cT c2nd cfv c2 cdiv co wceq cU cV cT c2nd cfv
      c2 cdiv co cotp c2nd cfv cT c2nd cfv c2 cdiv co wceq cT c1st cfv c1st
      cfv vu cv c1st cfv c1st cfv cle wbr vu cv c1st cfv c1st cfv vu cv c2nd
      cfv caddc co cT c1st cfv c1st cfv cT c2nd cfv caddc co cle wbr wa cT
      c1st cfv c1st cfv cU cV cT c2nd cfv c2 cdiv co cotp c1st cfv c1st cfv
      cle wbr cU cV cT c2nd cfv c2 cdiv co cotp c1st cfv c1st cfv cU cV cT
      c2nd cfv c2 cdiv co cotp c2nd cfv caddc co cT c1st cfv c1st cfv cT c2nd
      cfv caddc co cle wbr wa cT c1st cfv c2nd cfv vu cv c1st cfv c2nd cfv cle
      wbr vu cv c1st cfv c2nd cfv vu cv c2nd cfv caddc co cT c1st cfv c2nd cfv
      cT c2nd cfv caddc co cle wbr wa cT c1st cfv c2nd cfv cU cV cT c2nd cfv
      c2 cdiv co cotp c1st cfv c2nd cfv cle wbr cU cV cT c2nd cfv c2 cdiv co
      cotp c1st cfv c2nd cfv cU cV cT c2nd cfv c2 cdiv co cotp c2nd cfv caddc
      co cT c1st cfv c2nd cfv cT c2nd cfv caddc co cle wbr wa vu cv cU cV cT
      c2nd cfv c2 cdiv co cotp wceq vu cv c2nd cfv cU cV cT c2nd cfv c2 cdiv
      co cotp c2nd cfv cT c2nd cfv c2 cdiv co cT c2nd cfv c2 cdiv co vu cv cU
      cV cT c2nd cfv c2 cdiv co cotp wceq vu cv cU cV cT c2nd cfv c2 cdiv co
      cotp c2nd vu cv cU cV cT c2nd cfv c2 cdiv co cotp wceq id fveq2d vu cv
      cU cV cT c2nd cfv c2 cdiv co cotp wceq cT c2nd cfv cT c2nd cfv c2 cdiv
      cT c2nd cfv cT c2nd cfv wceq vu cv cU cV cT c2nd cfv c2 cdiv co cotp
      wceq cT c2nd cfv eqid a1i oveq1d eqeq12d vu cv cU cV cT c2nd cfv c2 cdiv
      co cotp wceq cT c1st cfv c1st cfv vu cv c1st cfv c1st cfv cle wbr cT
      c1st cfv c1st cfv cU cV cT c2nd cfv c2 cdiv co cotp c1st cfv c1st cfv
      cle wbr vu cv c1st cfv c1st cfv vu cv c2nd cfv caddc co cT c1st cfv c1st
      cfv cT c2nd cfv caddc co cle wbr cU cV cT c2nd cfv c2 cdiv co cotp c1st
      cfv c1st cfv cU cV cT c2nd cfv c2 cdiv co cotp c2nd cfv caddc co cT c1st
      cfv c1st cfv cT c2nd cfv caddc co cle wbr vu cv cU cV cT c2nd cfv c2
      cdiv co cotp wceq cT c1st cfv c1st cfv cT c1st cfv c1st cfv vu cv c1st
      cfv c1st cfv cU cV cT c2nd cfv c2 cdiv co cotp c1st cfv c1st cfv cle cT
      c1st cfv c1st cfv cT c1st cfv c1st cfv wceq vu cv cU cV cT c2nd cfv c2
      cdiv co cotp wceq cT c1st cfv c1st cfv eqid a1i vu cv cU cV cT c2nd cfv
      c2 cdiv co cotp wceq vu cv c1st cfv cU cV cT c2nd cfv c2 cdiv co cotp
      c1st cfv c1st vu cv cU cV cT c2nd cfv c2 cdiv co cotp wceq vu cv cU cV
      cT c2nd cfv c2 cdiv co cotp c1st vu cv cU cV cT c2nd cfv c2 cdiv co cotp
      wceq id fveq2d fveq2d breq12d vu cv cU cV cT c2nd cfv c2 cdiv co cotp
      wceq vu cv c1st cfv c1st cfv vu cv c2nd cfv caddc co cU cV cT c2nd cfv
      c2 cdiv co cotp c1st cfv c1st cfv cU cV cT c2nd cfv c2 cdiv co cotp c2nd
      cfv caddc co cT c1st cfv c1st cfv cT c2nd cfv caddc co cT c1st cfv c1st
      cfv cT c2nd cfv caddc co cle vu cv cU cV cT c2nd cfv c2 cdiv co cotp
      wceq vu cv c1st cfv c1st cfv cU cV cT c2nd cfv c2 cdiv co cotp c1st cfv
      c1st cfv vu cv c2nd cfv cU cV cT c2nd cfv c2 cdiv co cotp c2nd cfv caddc
      vu cv cU cV cT c2nd cfv c2 cdiv co cotp wceq vu cv c1st cfv cU cV cT
      c2nd cfv c2 cdiv co cotp c1st cfv c1st vu cv cU cV cT c2nd cfv c2 cdiv
      co cotp wceq vu cv cU cV cT c2nd cfv c2 cdiv co cotp c1st vu cv cU cV cT
      c2nd cfv c2 cdiv co cotp wceq id fveq2d fveq2d vu cv cU cV cT c2nd cfv
      c2 cdiv co cotp wceq vu cv cU cV cT c2nd cfv c2 cdiv co cotp c2nd vu cv
      cU cV cT c2nd cfv c2 cdiv co cotp wceq id fveq2d oveq12d vu cv cU cV cT
      c2nd cfv c2 cdiv co cotp wceq cT c1st cfv c1st cfv cT c1st cfv c1st cfv
      cT c2nd cfv cT c2nd cfv caddc cT c1st cfv c1st cfv cT c1st cfv c1st cfv
      wceq vu cv cU cV cT c2nd cfv c2 cdiv co cotp wceq cT c1st cfv c1st cfv
      eqid a1i cT c2nd cfv cT c2nd cfv wceq vu cv cU cV cT c2nd cfv c2 cdiv co
      cotp wceq cT c2nd cfv eqid a1i oveq12d breq12d anbi12d vu cv cU cV cT
      c2nd cfv c2 cdiv co cotp wceq cT c1st cfv c2nd cfv vu cv c1st cfv c2nd
      cfv cle wbr cT c1st cfv c2nd cfv cU cV cT c2nd cfv c2 cdiv co cotp c1st
      cfv c2nd cfv cle wbr vu cv c1st cfv c2nd cfv vu cv c2nd cfv caddc co cT
      c1st cfv c2nd cfv cT c2nd cfv caddc co cle wbr cU cV cT c2nd cfv c2 cdiv
      co cotp c1st cfv c2nd cfv cU cV cT c2nd cfv c2 cdiv co cotp c2nd cfv
      caddc co cT c1st cfv c2nd cfv cT c2nd cfv caddc co cle wbr vu cv cU cV
      cT c2nd cfv c2 cdiv co cotp wceq cT c1st cfv c2nd cfv cT c1st cfv c2nd
      cfv vu cv c1st cfv c2nd cfv cU cV cT c2nd cfv c2 cdiv co cotp c1st cfv
      c2nd cfv cle cT c1st cfv c2nd cfv cT c1st cfv c2nd cfv wceq vu cv cU cV
      cT c2nd cfv c2 cdiv co cotp wceq cT c1st cfv c2nd cfv eqid a1i vu cv cU
      cV cT c2nd cfv c2 cdiv co cotp wceq vu cv c1st cfv cU cV cT c2nd cfv c2
      cdiv co cotp c1st cfv c2nd vu cv cU cV cT c2nd cfv c2 cdiv co cotp wceq
      vu cv cU cV cT c2nd cfv c2 cdiv co cotp c1st vu cv cU cV cT c2nd cfv c2
      cdiv co cotp wceq id fveq2d fveq2d breq12d vu cv cU cV cT c2nd cfv c2
      cdiv co cotp wceq vu cv c1st cfv c2nd cfv vu cv c2nd cfv caddc co cU cV
      cT c2nd cfv c2 cdiv co cotp c1st cfv c2nd cfv cU cV cT c2nd cfv c2 cdiv
      co cotp c2nd cfv caddc co cT c1st cfv c2nd cfv cT c2nd cfv caddc co cT
      c1st cfv c2nd cfv cT c2nd cfv caddc co cle vu cv cU cV cT c2nd cfv c2
      cdiv co cotp wceq vu cv c1st cfv c2nd cfv cU cV cT c2nd cfv c2 cdiv co
      cotp c1st cfv c2nd cfv vu cv c2nd cfv cU cV cT c2nd cfv c2 cdiv co cotp
      c2nd cfv caddc vu cv cU cV cT c2nd cfv c2 cdiv co cotp wceq vu cv c1st
      cfv cU cV cT c2nd cfv c2 cdiv co cotp c1st cfv c2nd vu cv cU cV cT c2nd
      cfv c2 cdiv co cotp wceq vu cv cU cV cT c2nd cfv c2 cdiv co cotp c1st vu
      cv cU cV cT c2nd cfv c2 cdiv co cotp wceq id fveq2d fveq2d vu cv cU cV
      cT c2nd cfv c2 cdiv co cotp wceq vu cv cU cV cT c2nd cfv c2 cdiv co cotp
      c2nd vu cv cU cV cT c2nd cfv c2 cdiv co cotp wceq id fveq2d oveq12d vu
      cv cU cV cT c2nd cfv c2 cdiv co cotp wceq cT c1st cfv c2nd cfv cT c1st
      cfv c2nd cfv cT c2nd cfv cT c2nd cfv caddc cT c1st cfv c2nd cfv cT c1st
      cfv c2nd cfv wceq vu cv cU cV cT c2nd cfv c2 cdiv co cotp wceq cT c1st
      cfv c2nd cfv eqid a1i cT c2nd cfv cT c2nd cfv wceq vu cv cU cV cT c2nd
      cfv c2 cdiv co cotp wceq cT c2nd cfv eqid a1i oveq12d breq12d anbi12d
      3anbi123d wph cT c2nd cfv c2 cdiv co cW cU cV wph cT c2nd cfv cU cT c1st
      cfv c1st cfv rmgourspick.1 rmgourspick.3 rmgourspick.4 rmgoursshift wph
      cT c2nd cfv cV cT c1st cfv c2nd cfv rmgourspick.2 rmgourspick.3
      rmgourspick.5 rmgoursshift wph cT c2nd cfv c2 rmgourspick.3 c2 crp wcel
      wph 2rp a1i rpdivcld rmgourspick.6 rmgoursenter wph cU cV cT c2nd cfv c2
      cdiv co cotp c2nd cfv cT c2nd cfv c2 cdiv co wceq cT c1st cfv c1st cfv
      cU cV cT c2nd cfv c2 cdiv co cotp c1st cfv c1st cfv cle wbr cU cV cT
      c2nd cfv c2 cdiv co cotp c1st cfv c1st cfv cU cV cT c2nd cfv c2 cdiv co
      cotp c2nd cfv caddc co cT c1st cfv c1st cfv cT c2nd cfv caddc co cle wbr
      wa cT c1st cfv c2nd cfv cU cV cT c2nd cfv c2 cdiv co cotp c1st cfv c2nd
      cfv cle wbr cU cV cT c2nd cfv c2 cdiv co cotp c1st cfv c2nd cfv cU cV cT
      c2nd cfv c2 cdiv co cotp c2nd cfv caddc co cT c1st cfv c2nd cfv cT c2nd
      cfv caddc co cle wbr wa w3a cT c2nd cfv c2 cdiv co cT c2nd cfv c2 cdiv
      co wceq cT c1st cfv c1st cfv cU cle wbr cU cT c2nd cfv c2 cdiv co caddc
      co cT c1st cfv c1st cfv cT c2nd cfv caddc co cle wbr wa cT c1st cfv c2nd
      cfv cV cle wbr cV cT c2nd cfv c2 cdiv co caddc co cT c1st cfv c2nd cfv
      cT c2nd cfv caddc co cle wbr wa w3a wph cT c2nd cfv c2 cdiv co cT c2nd
      cfv c2 cdiv co wceq cT c1st cfv c1st cfv cU cle wbr cU cT c2nd cfv c2
      cdiv co caddc co cT c1st cfv c1st cfv cT c2nd cfv caddc co cle wbr wa cT
      c1st cfv c2nd cfv cV cle wbr cV cT c2nd cfv c2 cdiv co caddc co cT c1st
      cfv c2nd cfv cT c2nd cfv caddc co cle wbr wa cT c2nd cfv c2 cdiv co cT
      c2nd cfv c2 cdiv co wceq wph cT c2nd cfv c2 cdiv co eqid a1i wph cT c2nd
      cfv cU cT c1st cfv c1st cfv rmgourspick.1 rmgourspick.3 rmgourspick.4
      rmgoursinner wph cT c2nd cfv cV cT c1st cfv c2nd cfv rmgourspick.2
      rmgourspick.3 rmgourspick.5 rmgoursinner 3jca wph cU cV cT c2nd cfv c2
      cdiv co cotp c2nd cfv cT c2nd cfv c2 cdiv co wceq cT c2nd cfv c2 cdiv co
      cT c2nd cfv c2 cdiv co wceq cT c1st cfv c1st cfv cU cV cT c2nd cfv c2
      cdiv co cotp c1st cfv c1st cfv cle wbr cU cV cT c2nd cfv c2 cdiv co cotp
      c1st cfv c1st cfv cU cV cT c2nd cfv c2 cdiv co cotp c2nd cfv caddc co cT
      c1st cfv c1st cfv cT c2nd cfv caddc co cle wbr wa cT c1st cfv c1st cfv
      cU cle wbr cU cT c2nd cfv c2 cdiv co caddc co cT c1st cfv c1st cfv cT
      c2nd cfv caddc co cle wbr wa cT c1st cfv c2nd cfv cU cV cT c2nd cfv c2
      cdiv co cotp c1st cfv c2nd cfv cle wbr cU cV cT c2nd cfv c2 cdiv co cotp
      c1st cfv c2nd cfv cU cV cT c2nd cfv c2 cdiv co cotp c2nd cfv caddc co cT
      c1st cfv c2nd cfv cT c2nd cfv caddc co cle wbr wa cT c1st cfv c2nd cfv
      cV cle wbr cV cT c2nd cfv c2 cdiv co caddc co cT c1st cfv c2nd cfv cT
      c2nd cfv caddc co cle wbr wa wph cU cV cT c2nd cfv c2 cdiv co cotp c2nd
      cfv cT c2nd cfv c2 cdiv co cT c2nd cfv c2 cdiv co cT c2nd cfv c2 cdiv co
      wph cT c2nd cfv c2 cdiv co crp wcel cU cV cT c2nd cfv c2 cdiv co cotp
      c2nd cfv cT c2nd cfv c2 cdiv co wceq wph cT c2nd cfv c2 rmgourspick.3 c2
      crp wcel wph 2rp a1i rpdivcld cU cV cT c2nd cfv c2 cdiv co crp ot3rdg
      syl wph cT c2nd cfv cT c2nd cfv c2 cdiv cT c2nd cfv cT c2nd cfv wceq wph
      cT c2nd cfv eqid a1i oveq1d eqeq12d wph cT c1st cfv c1st cfv cU cV cT
      c2nd cfv c2 cdiv co cotp c1st cfv c1st cfv cle wbr cT c1st cfv c1st cfv
      cU cle wbr cU cV cT c2nd cfv c2 cdiv co cotp c1st cfv c1st cfv cU cV cT
      c2nd cfv c2 cdiv co cotp c2nd cfv caddc co cT c1st cfv c1st cfv cT c2nd
      cfv caddc co cle wbr cU cT c2nd cfv c2 cdiv co caddc co cT c1st cfv c1st
      cfv cT c2nd cfv caddc co cle wbr wph cT c1st cfv c1st cfv cT c1st cfv
      c1st cfv cU cV cT c2nd cfv c2 cdiv co cotp c1st cfv c1st cfv cU cle cT
      c1st cfv c1st cfv cT c1st cfv c1st cfv wceq wph cT c1st cfv c1st cfv
      eqid a1i wph cU cr wcel cV cr wcel cT c2nd cfv c2 cdiv co crp wcel cU cV
      cT c2nd cfv c2 cdiv co cotp c1st cfv c1st cfv cU wceq wph cT c2nd cfv cU
      cT c1st cfv c1st cfv rmgourspick.1 rmgourspick.3 rmgourspick.4
      rmgoursshift wph cT c2nd cfv cV cT c1st cfv c2nd cfv rmgourspick.2
      rmgourspick.3 rmgourspick.5 rmgoursshift wph cT c2nd cfv c2
      rmgourspick.3 c2 crp wcel wph 2rp a1i rpdivcld cU cV cT c2nd cfv c2 cdiv
      co cr cr crp ot1stg syl3anc breq12d wph cU cV cT c2nd cfv c2 cdiv co
      cotp c1st cfv c1st cfv cU cV cT c2nd cfv c2 cdiv co cotp c2nd cfv caddc
      co cU cT c2nd cfv c2 cdiv co caddc co cT c1st cfv c1st cfv cT c2nd cfv
      caddc co cT c1st cfv c1st cfv cT c2nd cfv caddc co cle wph cU cV cT c2nd
      cfv c2 cdiv co cotp c1st cfv c1st cfv cU cU cV cT c2nd cfv c2 cdiv co
      cotp c2nd cfv cT c2nd cfv c2 cdiv co caddc wph cU cr wcel cV cr wcel cT
      c2nd cfv c2 cdiv co crp wcel cU cV cT c2nd cfv c2 cdiv co cotp c1st cfv
      c1st cfv cU wceq wph cT c2nd cfv cU cT c1st cfv c1st cfv rmgourspick.1
      rmgourspick.3 rmgourspick.4 rmgoursshift wph cT c2nd cfv cV cT c1st cfv
      c2nd cfv rmgourspick.2 rmgourspick.3 rmgourspick.5 rmgoursshift wph cT
      c2nd cfv c2 rmgourspick.3 c2 crp wcel wph 2rp a1i rpdivcld cU cV cT c2nd
      cfv c2 cdiv co cr cr crp ot1stg syl3anc wph cT c2nd cfv c2 cdiv co crp
      wcel cU cV cT c2nd cfv c2 cdiv co cotp c2nd cfv cT c2nd cfv c2 cdiv co
      wceq wph cT c2nd cfv c2 rmgourspick.3 c2 crp wcel wph 2rp a1i rpdivcld
      cU cV cT c2nd cfv c2 cdiv co crp ot3rdg syl oveq12d wph cT c1st cfv c1st
      cfv cT c1st cfv c1st cfv cT c2nd cfv cT c2nd cfv caddc cT c1st cfv c1st
      cfv cT c1st cfv c1st cfv wceq wph cT c1st cfv c1st cfv eqid a1i cT c2nd
      cfv cT c2nd cfv wceq wph cT c2nd cfv eqid a1i oveq12d breq12d anbi12d
      wph cT c1st cfv c2nd cfv cU cV cT c2nd cfv c2 cdiv co cotp c1st cfv c2nd
      cfv cle wbr cT c1st cfv c2nd cfv cV cle wbr cU cV cT c2nd cfv c2 cdiv co
      cotp c1st cfv c2nd cfv cU cV cT c2nd cfv c2 cdiv co cotp c2nd cfv caddc
      co cT c1st cfv c2nd cfv cT c2nd cfv caddc co cle wbr cV cT c2nd cfv c2
      cdiv co caddc co cT c1st cfv c2nd cfv cT c2nd cfv caddc co cle wbr wph
      cT c1st cfv c2nd cfv cT c1st cfv c2nd cfv cU cV cT c2nd cfv c2 cdiv co
      cotp c1st cfv c2nd cfv cV cle cT c1st cfv c2nd cfv cT c1st cfv c2nd cfv
      wceq wph cT c1st cfv c2nd cfv eqid a1i wph cU cr wcel cV cr wcel cT c2nd
      cfv c2 cdiv co crp wcel cU cV cT c2nd cfv c2 cdiv co cotp c1st cfv c2nd
      cfv cV wceq wph cT c2nd cfv cU cT c1st cfv c1st cfv rmgourspick.1
      rmgourspick.3 rmgourspick.4 rmgoursshift wph cT c2nd cfv cV cT c1st cfv
      c2nd cfv rmgourspick.2 rmgourspick.3 rmgourspick.5 rmgoursshift wph cT
      c2nd cfv c2 rmgourspick.3 c2 crp wcel wph 2rp a1i rpdivcld cU cV cT c2nd
      cfv c2 cdiv co cr cr crp ot2ndg syl3anc breq12d wph cU cV cT c2nd cfv c2
      cdiv co cotp c1st cfv c2nd cfv cU cV cT c2nd cfv c2 cdiv co cotp c2nd
      cfv caddc co cV cT c2nd cfv c2 cdiv co caddc co cT c1st cfv c2nd cfv cT
      c2nd cfv caddc co cT c1st cfv c2nd cfv cT c2nd cfv caddc co cle wph cU
      cV cT c2nd cfv c2 cdiv co cotp c1st cfv c2nd cfv cV cU cV cT c2nd cfv c2
      cdiv co cotp c2nd cfv cT c2nd cfv c2 cdiv co caddc wph cU cr wcel cV cr
      wcel cT c2nd cfv c2 cdiv co crp wcel cU cV cT c2nd cfv c2 cdiv co cotp
      c1st cfv c2nd cfv cV wceq wph cT c2nd cfv cU cT c1st cfv c1st cfv
      rmgourspick.1 rmgourspick.3 rmgourspick.4 rmgoursshift wph cT c2nd cfv
      cV cT c1st cfv c2nd cfv rmgourspick.2 rmgourspick.3 rmgourspick.5
      rmgoursshift wph cT c2nd cfv c2 rmgourspick.3 c2 crp wcel wph 2rp a1i
      rpdivcld cU cV cT c2nd cfv c2 cdiv co cr cr crp ot2ndg syl3anc wph cT
      c2nd cfv c2 cdiv co crp wcel cU cV cT c2nd cfv c2 cdiv co cotp c2nd cfv
      cT c2nd cfv c2 cdiv co wceq wph cT c2nd cfv c2 rmgourspick.3 c2 crp wcel
      wph 2rp a1i rpdivcld cU cV cT c2nd cfv c2 cdiv co crp ot3rdg syl oveq12d
      wph cT c1st cfv c2nd cfv cT c1st cfv c2nd cfv cT c2nd cfv cT c2nd cfv
      caddc cT c1st cfv c2nd cfv cT c1st cfv c2nd cfv wceq wph cT c1st cfv
      c2nd cfv eqid a1i cT c2nd cfv cT c2nd cfv wceq wph cT c2nd cfv eqid a1i
      oveq12d breq12d anbi12d 3anbi123d mpbird rspcedvdw $.
$}

${
  $d u T $.
  $d u W $.
  rmgoursone.1 $e |- ( ph -> T e. ( ( ( RR X. RR ) X. RR+ ) i^i W ) ) $.
  rmgoursone.2 $e |- ( ph -> ( ( <. ( 1st ` ( 1st ` T ) ) , ( 2nd ` ( 1st ` T
    ) ) , ( ( 2nd ` T ) / 2 ) >. e. W \/ <. ( ( 1st ` ( 1st ` T ) ) + ( ( 2nd
    ` T ) / 2 ) ) , ( 2nd ` ( 1st ` T ) ) , ( ( 2nd ` T ) / 2 ) >. e. W ) \/ (
    <. ( 1st ` ( 1st ` T ) ) , ( ( 2nd ` ( 1st ` T ) ) + ( ( 2nd ` T ) / 2 ) )
    , ( ( 2nd ` T ) / 2 ) >. e. W \/ <. ( ( 1st ` ( 1st ` T ) ) + ( ( 2nd ` T
    ) / 2 ) ) , ( ( 2nd ` ( 1st ` T ) ) + ( ( 2nd ` T ) / 2 ) ) , ( ( 2nd ` T
    ) / 2 ) >. e. W ) ) ) $.
  $( The four-child alternative yields at least one allowed successor. $)
  rmgoursone $p |- ( ph -> E. u e. ( ( ( RR X. RR ) X. RR+ ) i^i W ) ( ( 2nd `
    u ) = ( ( 2nd ` T ) / 2 ) /\ ( ( 1st ` ( 1st ` T ) ) <_ ( 1st ` ( 1st ` u
    ) ) /\ ( ( 1st ` ( 1st ` u ) ) + ( 2nd ` u ) ) <_ ( ( 1st ` ( 1st ` T ) )
    + ( 2nd ` T ) ) ) /\ ( ( 2nd ` ( 1st ` T ) ) <_ ( 2nd ` ( 1st ` u ) ) /\ (
    ( 2nd ` ( 1st ` u ) ) + ( 2nd ` u ) ) <_ ( ( 2nd ` ( 1st ` T ) ) + ( 2nd `
    T ) ) ) ) ) $=
    wph cT c1st cfv c1st cfv cT c1st cfv c2nd cfv cT c2nd cfv c2 cdiv co cotp
      cW wcel cT c1st cfv c1st cfv cT c2nd cfv c2 cdiv co caddc co cT c1st cfv
      c2nd cfv cT c2nd cfv c2 cdiv co cotp cW wcel wo cT c1st cfv c1st cfv cT
      c1st cfv c2nd cfv cT c2nd cfv c2 cdiv co caddc co cT c2nd cfv c2 cdiv co
      cotp cW wcel cT c1st cfv c1st cfv cT c2nd cfv c2 cdiv co caddc co cT
      c1st cfv c2nd cfv cT c2nd cfv c2 cdiv co caddc co cT c2nd cfv c2 cdiv co
      cotp cW wcel wo wo vu cv c2nd cfv cT c2nd cfv c2 cdiv co wceq cT c1st
      cfv c1st cfv vu cv c1st cfv c1st cfv cle wbr vu cv c1st cfv c1st cfv vu
      cv c2nd cfv caddc co cT c1st cfv c1st cfv cT c2nd cfv caddc co cle wbr
      wa cT c1st cfv c2nd cfv vu cv c1st cfv c2nd cfv cle wbr vu cv c1st cfv
      c2nd cfv vu cv c2nd cfv caddc co cT c1st cfv c2nd cfv cT c2nd cfv caddc
      co cle wbr wa w3a vu cr cr cxp crp cxp cW cin wrex rmgoursone.2 wph cT
      c1st cfv c1st cfv cT c1st cfv c2nd cfv cT c2nd cfv c2 cdiv co cotp cW
      wcel cT c1st cfv c1st cfv cT c2nd cfv c2 cdiv co caddc co cT c1st cfv
      c2nd cfv cT c2nd cfv c2 cdiv co cotp cW wcel wo vu cv c2nd cfv cT c2nd
      cfv c2 cdiv co wceq cT c1st cfv c1st cfv vu cv c1st cfv c1st cfv cle wbr
      vu cv c1st cfv c1st cfv vu cv c2nd cfv caddc co cT c1st cfv c1st cfv cT
      c2nd cfv caddc co cle wbr wa cT c1st cfv c2nd cfv vu cv c1st cfv c2nd
      cfv cle wbr vu cv c1st cfv c2nd cfv vu cv c2nd cfv caddc co cT c1st cfv
      c2nd cfv cT c2nd cfv caddc co cle wbr wa w3a vu cr cr cxp crp cxp cW cin
      wrex cT c1st cfv c1st cfv cT c1st cfv c2nd cfv cT c2nd cfv c2 cdiv co
      caddc co cT c2nd cfv c2 cdiv co cotp cW wcel cT c1st cfv c1st cfv cT
      c2nd cfv c2 cdiv co caddc co cT c1st cfv c2nd cfv cT c2nd cfv c2 cdiv co
      caddc co cT c2nd cfv c2 cdiv co cotp cW wcel wo wph cT c1st cfv c1st cfv
      cT c1st cfv c2nd cfv cT c2nd cfv c2 cdiv co cotp cW wcel vu cv c2nd cfv
      cT c2nd cfv c2 cdiv co wceq cT c1st cfv c1st cfv vu cv c1st cfv c1st cfv
      cle wbr vu cv c1st cfv c1st cfv vu cv c2nd cfv caddc co cT c1st cfv c1st
      cfv cT c2nd cfv caddc co cle wbr wa cT c1st cfv c2nd cfv vu cv c1st cfv
      c2nd cfv cle wbr vu cv c1st cfv c2nd cfv vu cv c2nd cfv caddc co cT c1st
      cfv c2nd cfv cT c2nd cfv caddc co cle wbr wa w3a vu cr cr cxp crp cxp cW
      cin wrex cT c1st cfv c1st cfv cT c2nd cfv c2 cdiv co caddc co cT c1st
      cfv c2nd cfv cT c2nd cfv c2 cdiv co cotp cW wcel wph cT c1st cfv c1st
      cfv cT c1st cfv c2nd cfv cT c2nd cfv c2 cdiv co cotp cW wcel vu cv c2nd
      cfv cT c2nd cfv c2 cdiv co wceq cT c1st cfv c1st cfv vu cv c1st cfv c1st
      cfv cle wbr vu cv c1st cfv c1st cfv vu cv c2nd cfv caddc co cT c1st cfv
      c1st cfv cT c2nd cfv caddc co cle wbr wa cT c1st cfv c2nd cfv vu cv c1st
      cfv c2nd cfv cle wbr vu cv c1st cfv c2nd cfv vu cv c2nd cfv caddc co cT
      c1st cfv c2nd cfv cT c2nd cfv caddc co cle wbr wa w3a vu cr cr cxp crp
      cxp cW cin wrex wph cT c1st cfv c1st cfv cT c1st cfv c2nd cfv cT c2nd
      cfv c2 cdiv co cotp cW wcel wa vu cT cT c1st cfv c1st cfv cT c1st cfv
      c2nd cfv cW wph cT c1st cfv c1st cfv cr wcel cT c1st cfv c1st cfv cT
      c1st cfv c2nd cfv cT c2nd cfv c2 cdiv co cotp cW wcel wph cT c1st cfv
      c1st cfv cr wcel cT c1st cfv c2nd cfv cr wcel cT c2nd cfv crp wcel wph
      cT cW rmgoursone.1 rmgourstype simp1d adantr wph cT c1st cfv c2nd cfv cr
      wcel cT c1st cfv c1st cfv cT c1st cfv c2nd cfv cT c2nd cfv c2 cdiv co
      cotp cW wcel wph cT c1st cfv c1st cfv cr wcel cT c1st cfv c2nd cfv cr
      wcel cT c2nd cfv crp wcel wph cT cW rmgoursone.1 rmgourstype simp2d
      adantr wph cT c2nd cfv crp wcel cT c1st cfv c1st cfv cT c1st cfv c2nd
      cfv cT c2nd cfv c2 cdiv co cotp cW wcel wph cT c1st cfv c1st cfv cr wcel
      cT c1st cfv c2nd cfv cr wcel cT c2nd cfv crp wcel wph cT cW rmgoursone.1
      rmgourstype simp3d adantr wph cT c1st cfv c1st cfv cT c1st cfv c1st cfv
      wceq cT c1st cfv c1st cfv cT c1st cfv c1st cfv cT c2nd cfv c2 cdiv co
      caddc co wceq wo cT c1st cfv c1st cfv cT c1st cfv c2nd cfv cT c2nd cfv
      c2 cdiv co cotp cW wcel wph cT c1st cfv c1st cfv cT c1st cfv c1st cfv
      wceq cT c1st cfv c1st cfv cT c1st cfv c1st cfv cT c2nd cfv c2 cdiv co
      caddc co wceq cT c1st cfv c1st cfv cT c1st cfv c1st cfv wceq wph cT c1st
      cfv c1st cfv eqid a1i orcd adantr wph cT c1st cfv c2nd cfv cT c1st cfv
      c2nd cfv wceq cT c1st cfv c2nd cfv cT c1st cfv c2nd cfv cT c2nd cfv c2
      cdiv co caddc co wceq wo cT c1st cfv c1st cfv cT c1st cfv c2nd cfv cT
      c2nd cfv c2 cdiv co cotp cW wcel wph cT c1st cfv c2nd cfv cT c1st cfv
      c2nd cfv wceq cT c1st cfv c2nd cfv cT c1st cfv c2nd cfv cT c2nd cfv c2
      cdiv co caddc co wceq cT c1st cfv c2nd cfv cT c1st cfv c2nd cfv wceq wph
      cT c1st cfv c2nd cfv eqid a1i orcd adantr wph cT c1st cfv c1st cfv cT
      c1st cfv c2nd cfv cT c2nd cfv c2 cdiv co cotp cW wcel simpr rmgourspick
      ex wph cT c1st cfv c1st cfv cT c2nd cfv c2 cdiv co caddc co cT c1st cfv
      c2nd cfv cT c2nd cfv c2 cdiv co cotp cW wcel vu cv c2nd cfv cT c2nd cfv
      c2 cdiv co wceq cT c1st cfv c1st cfv vu cv c1st cfv c1st cfv cle wbr vu
      cv c1st cfv c1st cfv vu cv c2nd cfv caddc co cT c1st cfv c1st cfv cT
      c2nd cfv caddc co cle wbr wa cT c1st cfv c2nd cfv vu cv c1st cfv c2nd
      cfv cle wbr vu cv c1st cfv c2nd cfv vu cv c2nd cfv caddc co cT c1st cfv
      c2nd cfv cT c2nd cfv caddc co cle wbr wa w3a vu cr cr cxp crp cxp cW cin
      wrex wph cT c1st cfv c1st cfv cT c2nd cfv c2 cdiv co caddc co cT c1st
      cfv c2nd cfv cT c2nd cfv c2 cdiv co cotp cW wcel wa vu cT cT c1st cfv
      c1st cfv cT c2nd cfv c2 cdiv co caddc co cT c1st cfv c2nd cfv cW wph cT
      c1st cfv c1st cfv cr wcel cT c1st cfv c1st cfv cT c2nd cfv c2 cdiv co
      caddc co cT c1st cfv c2nd cfv cT c2nd cfv c2 cdiv co cotp cW wcel wph cT
      c1st cfv c1st cfv cr wcel cT c1st cfv c2nd cfv cr wcel cT c2nd cfv crp
      wcel wph cT cW rmgoursone.1 rmgourstype simp1d adantr wph cT c1st cfv
      c2nd cfv cr wcel cT c1st cfv c1st cfv cT c2nd cfv c2 cdiv co caddc co cT
      c1st cfv c2nd cfv cT c2nd cfv c2 cdiv co cotp cW wcel wph cT c1st cfv
      c1st cfv cr wcel cT c1st cfv c2nd cfv cr wcel cT c2nd cfv crp wcel wph
      cT cW rmgoursone.1 rmgourstype simp2d adantr wph cT c2nd cfv crp wcel cT
      c1st cfv c1st cfv cT c2nd cfv c2 cdiv co caddc co cT c1st cfv c2nd cfv
      cT c2nd cfv c2 cdiv co cotp cW wcel wph cT c1st cfv c1st cfv cr wcel cT
      c1st cfv c2nd cfv cr wcel cT c2nd cfv crp wcel wph cT cW rmgoursone.1
      rmgourstype simp3d adantr wph cT c1st cfv c1st cfv cT c2nd cfv c2 cdiv
      co caddc co cT c1st cfv c1st cfv wceq cT c1st cfv c1st cfv cT c2nd cfv
      c2 cdiv co caddc co cT c1st cfv c1st cfv cT c2nd cfv c2 cdiv co caddc co
      wceq wo cT c1st cfv c1st cfv cT c2nd cfv c2 cdiv co caddc co cT c1st cfv
      c2nd cfv cT c2nd cfv c2 cdiv co cotp cW wcel wph cT c1st cfv c1st cfv cT
      c2nd cfv c2 cdiv co caddc co cT c1st cfv c1st cfv cT c2nd cfv c2 cdiv co
      caddc co wceq cT c1st cfv c1st cfv cT c2nd cfv c2 cdiv co caddc co cT
      c1st cfv c1st cfv wceq cT c1st cfv c1st cfv cT c2nd cfv c2 cdiv co caddc
      co cT c1st cfv c1st cfv cT c2nd cfv c2 cdiv co caddc co wceq wph cT c1st
      cfv c1st cfv cT c2nd cfv c2 cdiv co caddc co eqid a1i olcd adantr wph cT
      c1st cfv c2nd cfv cT c1st cfv c2nd cfv wceq cT c1st cfv c2nd cfv cT c1st
      cfv c2nd cfv cT c2nd cfv c2 cdiv co caddc co wceq wo cT c1st cfv c1st
      cfv cT c2nd cfv c2 cdiv co caddc co cT c1st cfv c2nd cfv cT c2nd cfv c2
      cdiv co cotp cW wcel wph cT c1st cfv c2nd cfv cT c1st cfv c2nd cfv wceq
      cT c1st cfv c2nd cfv cT c1st cfv c2nd cfv cT c2nd cfv c2 cdiv co caddc
      co wceq cT c1st cfv c2nd cfv cT c1st cfv c2nd cfv wceq wph cT c1st cfv
      c2nd cfv eqid a1i orcd adantr wph cT c1st cfv c1st cfv cT c2nd cfv c2
      cdiv co caddc co cT c1st cfv c2nd cfv cT c2nd cfv c2 cdiv co cotp cW
      wcel simpr rmgourspick ex jaod wph cT c1st cfv c1st cfv cT c1st cfv c2nd
      cfv cT c2nd cfv c2 cdiv co caddc co cT c2nd cfv c2 cdiv co cotp cW wcel
      vu cv c2nd cfv cT c2nd cfv c2 cdiv co wceq cT c1st cfv c1st cfv vu cv
      c1st cfv c1st cfv cle wbr vu cv c1st cfv c1st cfv vu cv c2nd cfv caddc
      co cT c1st cfv c1st cfv cT c2nd cfv caddc co cle wbr wa cT c1st cfv c2nd
      cfv vu cv c1st cfv c2nd cfv cle wbr vu cv c1st cfv c2nd cfv vu cv c2nd
      cfv caddc co cT c1st cfv c2nd cfv cT c2nd cfv caddc co cle wbr wa w3a vu
      cr cr cxp crp cxp cW cin wrex cT c1st cfv c1st cfv cT c2nd cfv c2 cdiv
      co caddc co cT c1st cfv c2nd cfv cT c2nd cfv c2 cdiv co caddc co cT c2nd
      cfv c2 cdiv co cotp cW wcel wph cT c1st cfv c1st cfv cT c1st cfv c2nd
      cfv cT c2nd cfv c2 cdiv co caddc co cT c2nd cfv c2 cdiv co cotp cW wcel
      vu cv c2nd cfv cT c2nd cfv c2 cdiv co wceq cT c1st cfv c1st cfv vu cv
      c1st cfv c1st cfv cle wbr vu cv c1st cfv c1st cfv vu cv c2nd cfv caddc
      co cT c1st cfv c1st cfv cT c2nd cfv caddc co cle wbr wa cT c1st cfv c2nd
      cfv vu cv c1st cfv c2nd cfv cle wbr vu cv c1st cfv c2nd cfv vu cv c2nd
      cfv caddc co cT c1st cfv c2nd cfv cT c2nd cfv caddc co cle wbr wa w3a vu
      cr cr cxp crp cxp cW cin wrex wph cT c1st cfv c1st cfv cT c1st cfv c2nd
      cfv cT c2nd cfv c2 cdiv co caddc co cT c2nd cfv c2 cdiv co cotp cW wcel
      wa vu cT cT c1st cfv c1st cfv cT c1st cfv c2nd cfv cT c2nd cfv c2 cdiv
      co caddc co cW wph cT c1st cfv c1st cfv cr wcel cT c1st cfv c1st cfv cT
      c1st cfv c2nd cfv cT c2nd cfv c2 cdiv co caddc co cT c2nd cfv c2 cdiv co
      cotp cW wcel wph cT c1st cfv c1st cfv cr wcel cT c1st cfv c2nd cfv cr
      wcel cT c2nd cfv crp wcel wph cT cW rmgoursone.1 rmgourstype simp1d
      adantr wph cT c1st cfv c2nd cfv cr wcel cT c1st cfv c1st cfv cT c1st cfv
      c2nd cfv cT c2nd cfv c2 cdiv co caddc co cT c2nd cfv c2 cdiv co cotp cW
      wcel wph cT c1st cfv c1st cfv cr wcel cT c1st cfv c2nd cfv cr wcel cT
      c2nd cfv crp wcel wph cT cW rmgoursone.1 rmgourstype simp2d adantr wph
      cT c2nd cfv crp wcel cT c1st cfv c1st cfv cT c1st cfv c2nd cfv cT c2nd
      cfv c2 cdiv co caddc co cT c2nd cfv c2 cdiv co cotp cW wcel wph cT c1st
      cfv c1st cfv cr wcel cT c1st cfv c2nd cfv cr wcel cT c2nd cfv crp wcel
      wph cT cW rmgoursone.1 rmgourstype simp3d adantr wph cT c1st cfv c1st
      cfv cT c1st cfv c1st cfv wceq cT c1st cfv c1st cfv cT c1st cfv c1st cfv
      cT c2nd cfv c2 cdiv co caddc co wceq wo cT c1st cfv c1st cfv cT c1st cfv
      c2nd cfv cT c2nd cfv c2 cdiv co caddc co cT c2nd cfv c2 cdiv co cotp cW
      wcel wph cT c1st cfv c1st cfv cT c1st cfv c1st cfv wceq cT c1st cfv c1st
      cfv cT c1st cfv c1st cfv cT c2nd cfv c2 cdiv co caddc co wceq cT c1st
      cfv c1st cfv cT c1st cfv c1st cfv wceq wph cT c1st cfv c1st cfv eqid a1i
      orcd adantr wph cT c1st cfv c2nd cfv cT c2nd cfv c2 cdiv co caddc co cT
      c1st cfv c2nd cfv wceq cT c1st cfv c2nd cfv cT c2nd cfv c2 cdiv co caddc
      co cT c1st cfv c2nd cfv cT c2nd cfv c2 cdiv co caddc co wceq wo cT c1st
      cfv c1st cfv cT c1st cfv c2nd cfv cT c2nd cfv c2 cdiv co caddc co cT
      c2nd cfv c2 cdiv co cotp cW wcel wph cT c1st cfv c2nd cfv cT c2nd cfv c2
      cdiv co caddc co cT c1st cfv c2nd cfv cT c2nd cfv c2 cdiv co caddc co
      wceq cT c1st cfv c2nd cfv cT c2nd cfv c2 cdiv co caddc co cT c1st cfv
      c2nd cfv wceq cT c1st cfv c2nd cfv cT c2nd cfv c2 cdiv co caddc co cT
      c1st cfv c2nd cfv cT c2nd cfv c2 cdiv co caddc co wceq wph cT c1st cfv
      c2nd cfv cT c2nd cfv c2 cdiv co caddc co eqid a1i olcd adantr wph cT
      c1st cfv c1st cfv cT c1st cfv c2nd cfv cT c2nd cfv c2 cdiv co caddc co
      cT c2nd cfv c2 cdiv co cotp cW wcel simpr rmgourspick ex wph cT c1st cfv
      c1st cfv cT c2nd cfv c2 cdiv co caddc co cT c1st cfv c2nd cfv cT c2nd
      cfv c2 cdiv co caddc co cT c2nd cfv c2 cdiv co cotp cW wcel vu cv c2nd
      cfv cT c2nd cfv c2 cdiv co wceq cT c1st cfv c1st cfv vu cv c1st cfv c1st
      cfv cle wbr vu cv c1st cfv c1st cfv vu cv c2nd cfv caddc co cT c1st cfv
      c1st cfv cT c2nd cfv caddc co cle wbr wa cT c1st cfv c2nd cfv vu cv c1st
      cfv c2nd cfv cle wbr vu cv c1st cfv c2nd cfv vu cv c2nd cfv caddc co cT
      c1st cfv c2nd cfv cT c2nd cfv caddc co cle wbr wa w3a vu cr cr cxp crp
      cxp cW cin wrex wph cT c1st cfv c1st cfv cT c2nd cfv c2 cdiv co caddc co
      cT c1st cfv c2nd cfv cT c2nd cfv c2 cdiv co caddc co cT c2nd cfv c2 cdiv
      co cotp cW wcel wa vu cT cT c1st cfv c1st cfv cT c2nd cfv c2 cdiv co
      caddc co cT c1st cfv c2nd cfv cT c2nd cfv c2 cdiv co caddc co cW wph cT
      c1st cfv c1st cfv cr wcel cT c1st cfv c1st cfv cT c2nd cfv c2 cdiv co
      caddc co cT c1st cfv c2nd cfv cT c2nd cfv c2 cdiv co caddc co cT c2nd
      cfv c2 cdiv co cotp cW wcel wph cT c1st cfv c1st cfv cr wcel cT c1st cfv
      c2nd cfv cr wcel cT c2nd cfv crp wcel wph cT cW rmgoursone.1 rmgourstype
      simp1d adantr wph cT c1st cfv c2nd cfv cr wcel cT c1st cfv c1st cfv cT
      c2nd cfv c2 cdiv co caddc co cT c1st cfv c2nd cfv cT c2nd cfv c2 cdiv co
      caddc co cT c2nd cfv c2 cdiv co cotp cW wcel wph cT c1st cfv c1st cfv cr
      wcel cT c1st cfv c2nd cfv cr wcel cT c2nd cfv crp wcel wph cT cW
      rmgoursone.1 rmgourstype simp2d adantr wph cT c2nd cfv crp wcel cT c1st
      cfv c1st cfv cT c2nd cfv c2 cdiv co caddc co cT c1st cfv c2nd cfv cT
      c2nd cfv c2 cdiv co caddc co cT c2nd cfv c2 cdiv co cotp cW wcel wph cT
      c1st cfv c1st cfv cr wcel cT c1st cfv c2nd cfv cr wcel cT c2nd cfv crp
      wcel wph cT cW rmgoursone.1 rmgourstype simp3d adantr wph cT c1st cfv
      c1st cfv cT c2nd cfv c2 cdiv co caddc co cT c1st cfv c1st cfv wceq cT
      c1st cfv c1st cfv cT c2nd cfv c2 cdiv co caddc co cT c1st cfv c1st cfv
      cT c2nd cfv c2 cdiv co caddc co wceq wo cT c1st cfv c1st cfv cT c2nd cfv
      c2 cdiv co caddc co cT c1st cfv c2nd cfv cT c2nd cfv c2 cdiv co caddc co
      cT c2nd cfv c2 cdiv co cotp cW wcel wph cT c1st cfv c1st cfv cT c2nd cfv
      c2 cdiv co caddc co cT c1st cfv c1st cfv cT c2nd cfv c2 cdiv co caddc co
      wceq cT c1st cfv c1st cfv cT c2nd cfv c2 cdiv co caddc co cT c1st cfv
      c1st cfv wceq cT c1st cfv c1st cfv cT c2nd cfv c2 cdiv co caddc co cT
      c1st cfv c1st cfv cT c2nd cfv c2 cdiv co caddc co wceq wph cT c1st cfv
      c1st cfv cT c2nd cfv c2 cdiv co caddc co eqid a1i olcd adantr wph cT
      c1st cfv c2nd cfv cT c2nd cfv c2 cdiv co caddc co cT c1st cfv c2nd cfv
      wceq cT c1st cfv c2nd cfv cT c2nd cfv c2 cdiv co caddc co cT c1st cfv
      c2nd cfv cT c2nd cfv c2 cdiv co caddc co wceq wo cT c1st cfv c1st cfv cT
      c2nd cfv c2 cdiv co caddc co cT c1st cfv c2nd cfv cT c2nd cfv c2 cdiv co
      caddc co cT c2nd cfv c2 cdiv co cotp cW wcel wph cT c1st cfv c2nd cfv cT
      c2nd cfv c2 cdiv co caddc co cT c1st cfv c2nd cfv cT c2nd cfv c2 cdiv co
      caddc co wceq cT c1st cfv c2nd cfv cT c2nd cfv c2 cdiv co caddc co cT
      c1st cfv c2nd cfv wceq cT c1st cfv c2nd cfv cT c2nd cfv c2 cdiv co caddc
      co cT c1st cfv c2nd cfv cT c2nd cfv c2 cdiv co caddc co wceq wph cT c1st
      cfv c2nd cfv cT c2nd cfv c2 cdiv co caddc co eqid a1i olcd adantr wph cT
      c1st cfv c1st cfv cT c2nd cfv c2 cdiv co caddc co cT c1st cfv c2nd cfv
      cT c2nd cfv c2 cdiv co caddc co cT c2nd cfv c2 cdiv co cotp cW wcel
      simpr rmgourspick ex jaod jaod mpd $.
$}

${
  $d x y r t u $.
  $d x W $.
  $d y W $.
  $d r W $.
  $d t W $.
  $d u W $.
  $d x ph $.
  $d y ph $.
  $d r ph $.
  $d t ph $.
  rmgourschildren.1 $e |- ( ( ph /\ ( x e. RR /\ y e. RR /\ r e. RR+ ) ) -> (
    <. x , y , r >. e. W -> ( ( <. x , y , ( r / 2 ) >. e. W \/ <. ( x + ( r /
    2 ) ) , y , ( r / 2 ) >. e. W ) \/ ( <. x , ( y + ( r / 2 ) ) , ( r / 2 )
    >. e. W \/ <. ( x + ( r / 2 ) ) , ( y + ( r / 2 ) ) , ( r / 2 ) >. e. W )
    ) ) ) $.
  $( The coordinatewise subdivision rule gives a serial relation on valid bad
    squares. $)
  rmgourschildren $p |- ( ph -> A. t e. ( ( ( RR X. RR ) X. RR+ ) i^i W ) E. u
    e. ( ( ( RR X. RR ) X. RR+ ) i^i W ) ( ( 2nd ` u ) = ( ( 2nd ` t ) / 2 )
    /\ ( ( 1st ` ( 1st ` t ) ) <_ ( 1st ` ( 1st ` u ) ) /\ ( ( 1st ` ( 1st ` u
    ) ) + ( 2nd ` u ) ) <_ ( ( 1st ` ( 1st ` t ) ) + ( 2nd ` t ) ) ) /\ ( (
    2nd ` ( 1st ` t ) ) <_ ( 2nd ` ( 1st ` u ) ) /\ ( ( 2nd ` ( 1st ` u ) ) +
    ( 2nd ` u ) ) <_ ( ( 2nd ` ( 1st ` t ) ) + ( 2nd ` t ) ) ) ) ) $=
    wph vu cv c2nd cfv vt cv c2nd cfv c2 cdiv co wceq vt cv c1st cfv c1st cfv
      vu cv c1st cfv c1st cfv cle wbr vu cv c1st cfv c1st cfv vu cv c2nd cfv
      caddc co vt cv c1st cfv c1st cfv vt cv c2nd cfv caddc co cle wbr wa vt
      cv c1st cfv c2nd cfv vu cv c1st cfv c2nd cfv cle wbr vu cv c1st cfv c2nd
      cfv vu cv c2nd cfv caddc co vt cv c1st cfv c2nd cfv vt cv c2nd cfv caddc
      co cle wbr wa w3a vu cr cr cxp crp cxp cW cin wrex vt cr cr cxp crp cxp
      cW cin wph vt cv cr cr cxp crp cxp cW cin wcel wa vu vt cv cW wph vt cv
      cr cr cxp crp cxp cW cin wcel simpr wph vt cv cr cr cxp crp cxp cW cin
      wcel wa vt cv c1st cfv c1st cfv vt cv c1st cfv c2nd cfv vt cv c2nd cfv
      cotp cW wcel vt cv c1st cfv c1st cfv vt cv c1st cfv c2nd cfv vt cv c2nd
      cfv c2 cdiv co cotp cW wcel vt cv c1st cfv c1st cfv vt cv c2nd cfv c2
      cdiv co caddc co vt cv c1st cfv c2nd cfv vt cv c2nd cfv c2 cdiv co cotp
      cW wcel wo vt cv c1st cfv c1st cfv vt cv c1st cfv c2nd cfv vt cv c2nd
      cfv c2 cdiv co caddc co vt cv c2nd cfv c2 cdiv co cotp cW wcel vt cv
      c1st cfv c1st cfv vt cv c2nd cfv c2 cdiv co caddc co vt cv c1st cfv c2nd
      cfv vt cv c2nd cfv c2 cdiv co caddc co vt cv c2nd cfv c2 cdiv co cotp cW
      wcel wo wo wph vt cv cr cr cxp crp cxp cW cin wcel wa vt cv cW wph vt cv
      cr cr cxp crp cxp cW cin wcel simpr rmgoursbad wph vt cv cr cr cxp crp
      cxp cW cin wcel wa vx cv vy cv vr cv cotp cW wcel vx cv vy cv vr cv c2
      cdiv co cotp cW wcel vx cv vr cv c2 cdiv co caddc co vy cv vr cv c2 cdiv
      co cotp cW wcel wo vx cv vy cv vr cv c2 cdiv co caddc co vr cv c2 cdiv
      co cotp cW wcel vx cv vr cv c2 cdiv co caddc co vy cv vr cv c2 cdiv co
      caddc co vr cv c2 cdiv co cotp cW wcel wo wo wi vt cv c1st cfv c1st cfv
      vt cv c1st cfv c2nd cfv vt cv c2nd cfv cotp cW wcel vt cv c1st cfv c1st
      cfv vt cv c1st cfv c2nd cfv vt cv c2nd cfv c2 cdiv co cotp cW wcel vt cv
      c1st cfv c1st cfv vt cv c2nd cfv c2 cdiv co caddc co vt cv c1st cfv c2nd
      cfv vt cv c2nd cfv c2 cdiv co cotp cW wcel wo vt cv c1st cfv c1st cfv vt
      cv c1st cfv c2nd cfv vt cv c2nd cfv c2 cdiv co caddc co vt cv c2nd cfv
      c2 cdiv co cotp cW wcel vt cv c1st cfv c1st cfv vt cv c2nd cfv c2 cdiv
      co caddc co vt cv c1st cfv c2nd cfv vt cv c2nd cfv c2 cdiv co caddc co
      vt cv c2nd cfv c2 cdiv co cotp cW wcel wo wo wi vt cv c1st cfv c1st cfv
      vy cv vr cv cotp cW wcel vt cv c1st cfv c1st cfv vy cv vr cv c2 cdiv co
      cotp cW wcel vt cv c1st cfv c1st cfv vr cv c2 cdiv co caddc co vy cv vr
      cv c2 cdiv co cotp cW wcel wo vt cv c1st cfv c1st cfv vy cv vr cv c2
      cdiv co caddc co vr cv c2 cdiv co cotp cW wcel vt cv c1st cfv c1st cfv
      vr cv c2 cdiv co caddc co vy cv vr cv c2 cdiv co caddc co vr cv c2 cdiv
      co cotp cW wcel wo wo wi vt cv c1st cfv c1st cfv vt cv c1st cfv c2nd cfv
      vr cv cotp cW wcel vt cv c1st cfv c1st cfv vt cv c1st cfv c2nd cfv vr cv
      c2 cdiv co cotp cW wcel vt cv c1st cfv c1st cfv vr cv c2 cdiv co caddc
      co vt cv c1st cfv c2nd cfv vr cv c2 cdiv co cotp cW wcel wo vt cv c1st
      cfv c1st cfv vt cv c1st cfv c2nd cfv vr cv c2 cdiv co caddc co vr cv c2
      cdiv co cotp cW wcel vt cv c1st cfv c1st cfv vr cv c2 cdiv co caddc co
      vt cv c1st cfv c2nd cfv vr cv c2 cdiv co caddc co vr cv c2 cdiv co cotp
      cW wcel wo wo wi vx vy vr vt cv c1st cfv c1st cfv vt cv c1st cfv c2nd
      cfv vt cv c2nd cfv cr cr crp vx cv vt cv c1st cfv c1st cfv wceq vx cv vy
      cv vr cv cotp cW wcel vt cv c1st cfv c1st cfv vy cv vr cv cotp cW wcel
      vx cv vy cv vr cv c2 cdiv co cotp cW wcel vx cv vr cv c2 cdiv co caddc
      co vy cv vr cv c2 cdiv co cotp cW wcel wo vx cv vy cv vr cv c2 cdiv co
      caddc co vr cv c2 cdiv co cotp cW wcel vx cv vr cv c2 cdiv co caddc co
      vy cv vr cv c2 cdiv co caddc co vr cv c2 cdiv co cotp cW wcel wo wo vt
      cv c1st cfv c1st cfv vy cv vr cv c2 cdiv co cotp cW wcel vt cv c1st cfv
      c1st cfv vr cv c2 cdiv co caddc co vy cv vr cv c2 cdiv co cotp cW wcel
      wo vt cv c1st cfv c1st cfv vy cv vr cv c2 cdiv co caddc co vr cv c2 cdiv
      co cotp cW wcel vt cv c1st cfv c1st cfv vr cv c2 cdiv co caddc co vy cv
      vr cv c2 cdiv co caddc co vr cv c2 cdiv co cotp cW wcel wo wo vx cv vt
      cv c1st cfv c1st cfv wceq vx cv vy cv vr cv cotp vt cv c1st cfv c1st cfv
      vy cv vr cv cotp cW vx cv vt cv c1st cfv c1st cfv wceq vx cv vt cv c1st
      cfv c1st cfv vy cv vy cv vr cv vr cv vx cv vt cv c1st cfv c1st cfv wceq
      id vy cv vy cv wceq vx cv vt cv c1st cfv c1st cfv wceq vy cv eqid a1i vr
      cv vr cv wceq vx cv vt cv c1st cfv c1st cfv wceq vr cv eqid a1i oteq123d
      eleq1d vx cv vt cv c1st cfv c1st cfv wceq vx cv vy cv vr cv c2 cdiv co
      cotp cW wcel vx cv vr cv c2 cdiv co caddc co vy cv vr cv c2 cdiv co cotp
      cW wcel wo vt cv c1st cfv c1st cfv vy cv vr cv c2 cdiv co cotp cW wcel
      vt cv c1st cfv c1st cfv vr cv c2 cdiv co caddc co vy cv vr cv c2 cdiv co
      cotp cW wcel wo vx cv vy cv vr cv c2 cdiv co caddc co vr cv c2 cdiv co
      cotp cW wcel vx cv vr cv c2 cdiv co caddc co vy cv vr cv c2 cdiv co
      caddc co vr cv c2 cdiv co cotp cW wcel wo vt cv c1st cfv c1st cfv vy cv
      vr cv c2 cdiv co caddc co vr cv c2 cdiv co cotp cW wcel vt cv c1st cfv
      c1st cfv vr cv c2 cdiv co caddc co vy cv vr cv c2 cdiv co caddc co vr cv
      c2 cdiv co cotp cW wcel wo vx cv vt cv c1st cfv c1st cfv wceq vx cv vy
      cv vr cv c2 cdiv co cotp cW wcel vt cv c1st cfv c1st cfv vy cv vr cv c2
      cdiv co cotp cW wcel vx cv vr cv c2 cdiv co caddc co vy cv vr cv c2 cdiv
      co cotp cW wcel vt cv c1st cfv c1st cfv vr cv c2 cdiv co caddc co vy cv
      vr cv c2 cdiv co cotp cW wcel vx cv vt cv c1st cfv c1st cfv wceq vx cv
      vy cv vr cv c2 cdiv co cotp vt cv c1st cfv c1st cfv vy cv vr cv c2 cdiv
      co cotp cW vx cv vt cv c1st cfv c1st cfv wceq vx cv vt cv c1st cfv c1st
      cfv vy cv vy cv vr cv c2 cdiv co vr cv c2 cdiv co vx cv vt cv c1st cfv
      c1st cfv wceq id vy cv vy cv wceq vx cv vt cv c1st cfv c1st cfv wceq vy
      cv eqid a1i vx cv vt cv c1st cfv c1st cfv wceq vr cv vr cv c2 cdiv vr cv
      vr cv wceq vx cv vt cv c1st cfv c1st cfv wceq vr cv eqid a1i oveq1d
      oteq123d eleq1d vx cv vt cv c1st cfv c1st cfv wceq vx cv vr cv c2 cdiv
      co caddc co vy cv vr cv c2 cdiv co cotp vt cv c1st cfv c1st cfv vr cv c2
      cdiv co caddc co vy cv vr cv c2 cdiv co cotp cW vx cv vt cv c1st cfv
      c1st cfv wceq vx cv vr cv c2 cdiv co caddc co vt cv c1st cfv c1st cfv vr
      cv c2 cdiv co caddc co vy cv vy cv vr cv c2 cdiv co vr cv c2 cdiv co vx
      cv vt cv c1st cfv c1st cfv wceq vx cv vt cv c1st cfv c1st cfv vr cv c2
      cdiv co vr cv c2 cdiv co caddc vx cv vt cv c1st cfv c1st cfv wceq id vx
      cv vt cv c1st cfv c1st cfv wceq vr cv vr cv c2 cdiv vr cv vr cv wceq vx
      cv vt cv c1st cfv c1st cfv wceq vr cv eqid a1i oveq1d oveq12d vy cv vy
      cv wceq vx cv vt cv c1st cfv c1st cfv wceq vy cv eqid a1i vx cv vt cv
      c1st cfv c1st cfv wceq vr cv vr cv c2 cdiv vr cv vr cv wceq vx cv vt cv
      c1st cfv c1st cfv wceq vr cv eqid a1i oveq1d oteq123d eleq1d orbi12d vx
      cv vt cv c1st cfv c1st cfv wceq vx cv vy cv vr cv c2 cdiv co caddc co vr
      cv c2 cdiv co cotp cW wcel vt cv c1st cfv c1st cfv vy cv vr cv c2 cdiv
      co caddc co vr cv c2 cdiv co cotp cW wcel vx cv vr cv c2 cdiv co caddc
      co vy cv vr cv c2 cdiv co caddc co vr cv c2 cdiv co cotp cW wcel vt cv
      c1st cfv c1st cfv vr cv c2 cdiv co caddc co vy cv vr cv c2 cdiv co caddc
      co vr cv c2 cdiv co cotp cW wcel vx cv vt cv c1st cfv c1st cfv wceq vx
      cv vy cv vr cv c2 cdiv co caddc co vr cv c2 cdiv co cotp vt cv c1st cfv
      c1st cfv vy cv vr cv c2 cdiv co caddc co vr cv c2 cdiv co cotp cW vx cv
      vt cv c1st cfv c1st cfv wceq vx cv vt cv c1st cfv c1st cfv vy cv vr cv
      c2 cdiv co caddc co vy cv vr cv c2 cdiv co caddc co vr cv c2 cdiv co vr
      cv c2 cdiv co vx cv vt cv c1st cfv c1st cfv wceq id vx cv vt cv c1st cfv
      c1st cfv wceq vy cv vy cv vr cv c2 cdiv co vr cv c2 cdiv co caddc vy cv
      vy cv wceq vx cv vt cv c1st cfv c1st cfv wceq vy cv eqid a1i vx cv vt cv
      c1st cfv c1st cfv wceq vr cv vr cv c2 cdiv vr cv vr cv wceq vx cv vt cv
      c1st cfv c1st cfv wceq vr cv eqid a1i oveq1d oveq12d vx cv vt cv c1st
      cfv c1st cfv wceq vr cv vr cv c2 cdiv vr cv vr cv wceq vx cv vt cv c1st
      cfv c1st cfv wceq vr cv eqid a1i oveq1d oteq123d eleq1d vx cv vt cv c1st
      cfv c1st cfv wceq vx cv vr cv c2 cdiv co caddc co vy cv vr cv c2 cdiv co
      caddc co vr cv c2 cdiv co cotp vt cv c1st cfv c1st cfv vr cv c2 cdiv co
      caddc co vy cv vr cv c2 cdiv co caddc co vr cv c2 cdiv co cotp cW vx cv
      vt cv c1st cfv c1st cfv wceq vx cv vr cv c2 cdiv co caddc co vt cv c1st
      cfv c1st cfv vr cv c2 cdiv co caddc co vy cv vr cv c2 cdiv co caddc co
      vy cv vr cv c2 cdiv co caddc co vr cv c2 cdiv co vr cv c2 cdiv co vx cv
      vt cv c1st cfv c1st cfv wceq vx cv vt cv c1st cfv c1st cfv vr cv c2 cdiv
      co vr cv c2 cdiv co caddc vx cv vt cv c1st cfv c1st cfv wceq id vx cv vt
      cv c1st cfv c1st cfv wceq vr cv vr cv c2 cdiv vr cv vr cv wceq vx cv vt
      cv c1st cfv c1st cfv wceq vr cv eqid a1i oveq1d oveq12d vx cv vt cv c1st
      cfv c1st cfv wceq vy cv vy cv vr cv c2 cdiv co vr cv c2 cdiv co caddc vy
      cv vy cv wceq vx cv vt cv c1st cfv c1st cfv wceq vy cv eqid a1i vx cv vt
      cv c1st cfv c1st cfv wceq vr cv vr cv c2 cdiv vr cv vr cv wceq vx cv vt
      cv c1st cfv c1st cfv wceq vr cv eqid a1i oveq1d oveq12d vx cv vt cv c1st
      cfv c1st cfv wceq vr cv vr cv c2 cdiv vr cv vr cv wceq vx cv vt cv c1st
      cfv c1st cfv wceq vr cv eqid a1i oveq1d oteq123d eleq1d orbi12d orbi12d
      imbi12d vy cv vt cv c1st cfv c2nd cfv wceq vt cv c1st cfv c1st cfv vy cv
      vr cv cotp cW wcel vt cv c1st cfv c1st cfv vt cv c1st cfv c2nd cfv vr cv
      cotp cW wcel vt cv c1st cfv c1st cfv vy cv vr cv c2 cdiv co cotp cW wcel
      vt cv c1st cfv c1st cfv vr cv c2 cdiv co caddc co vy cv vr cv c2 cdiv co
      cotp cW wcel wo vt cv c1st cfv c1st cfv vy cv vr cv c2 cdiv co caddc co
      vr cv c2 cdiv co cotp cW wcel vt cv c1st cfv c1st cfv vr cv c2 cdiv co
      caddc co vy cv vr cv c2 cdiv co caddc co vr cv c2 cdiv co cotp cW wcel
      wo wo vt cv c1st cfv c1st cfv vt cv c1st cfv c2nd cfv vr cv c2 cdiv co
      cotp cW wcel vt cv c1st cfv c1st cfv vr cv c2 cdiv co caddc co vt cv
      c1st cfv c2nd cfv vr cv c2 cdiv co cotp cW wcel wo vt cv c1st cfv c1st
      cfv vt cv c1st cfv c2nd cfv vr cv c2 cdiv co caddc co vr cv c2 cdiv co
      cotp cW wcel vt cv c1st cfv c1st cfv vr cv c2 cdiv co caddc co vt cv
      c1st cfv c2nd cfv vr cv c2 cdiv co caddc co vr cv c2 cdiv co cotp cW
      wcel wo wo vy cv vt cv c1st cfv c2nd cfv wceq vt cv c1st cfv c1st cfv vy
      cv vr cv cotp vt cv c1st cfv c1st cfv vt cv c1st cfv c2nd cfv vr cv cotp
      cW vy cv vt cv c1st cfv c2nd cfv wceq vt cv c1st cfv c1st cfv vt cv c1st
      cfv c1st cfv vy cv vt cv c1st cfv c2nd cfv vr cv vr cv vt cv c1st cfv
      c1st cfv vt cv c1st cfv c1st cfv wceq vy cv vt cv c1st cfv c2nd cfv wceq
      vt cv c1st cfv c1st cfv eqid a1i vy cv vt cv c1st cfv c2nd cfv wceq id
      vr cv vr cv wceq vy cv vt cv c1st cfv c2nd cfv wceq vr cv eqid a1i
      oteq123d eleq1d vy cv vt cv c1st cfv c2nd cfv wceq vt cv c1st cfv c1st
      cfv vy cv vr cv c2 cdiv co cotp cW wcel vt cv c1st cfv c1st cfv vr cv c2
      cdiv co caddc co vy cv vr cv c2 cdiv co cotp cW wcel wo vt cv c1st cfv
      c1st cfv vt cv c1st cfv c2nd cfv vr cv c2 cdiv co cotp cW wcel vt cv
      c1st cfv c1st cfv vr cv c2 cdiv co caddc co vt cv c1st cfv c2nd cfv vr
      cv c2 cdiv co cotp cW wcel wo vt cv c1st cfv c1st cfv vy cv vr cv c2
      cdiv co caddc co vr cv c2 cdiv co cotp cW wcel vt cv c1st cfv c1st cfv
      vr cv c2 cdiv co caddc co vy cv vr cv c2 cdiv co caddc co vr cv c2 cdiv
      co cotp cW wcel wo vt cv c1st cfv c1st cfv vt cv c1st cfv c2nd cfv vr cv
      c2 cdiv co caddc co vr cv c2 cdiv co cotp cW wcel vt cv c1st cfv c1st
      cfv vr cv c2 cdiv co caddc co vt cv c1st cfv c2nd cfv vr cv c2 cdiv co
      caddc co vr cv c2 cdiv co cotp cW wcel wo vy cv vt cv c1st cfv c2nd cfv
      wceq vt cv c1st cfv c1st cfv vy cv vr cv c2 cdiv co cotp cW wcel vt cv
      c1st cfv c1st cfv vt cv c1st cfv c2nd cfv vr cv c2 cdiv co cotp cW wcel
      vt cv c1st cfv c1st cfv vr cv c2 cdiv co caddc co vy cv vr cv c2 cdiv co
      cotp cW wcel vt cv c1st cfv c1st cfv vr cv c2 cdiv co caddc co vt cv
      c1st cfv c2nd cfv vr cv c2 cdiv co cotp cW wcel vy cv vt cv c1st cfv
      c2nd cfv wceq vt cv c1st cfv c1st cfv vy cv vr cv c2 cdiv co cotp vt cv
      c1st cfv c1st cfv vt cv c1st cfv c2nd cfv vr cv c2 cdiv co cotp cW vy cv
      vt cv c1st cfv c2nd cfv wceq vt cv c1st cfv c1st cfv vt cv c1st cfv c1st
      cfv vy cv vt cv c1st cfv c2nd cfv vr cv c2 cdiv co vr cv c2 cdiv co vt
      cv c1st cfv c1st cfv vt cv c1st cfv c1st cfv wceq vy cv vt cv c1st cfv
      c2nd cfv wceq vt cv c1st cfv c1st cfv eqid a1i vy cv vt cv c1st cfv c2nd
      cfv wceq id vy cv vt cv c1st cfv c2nd cfv wceq vr cv vr cv c2 cdiv vr cv
      vr cv wceq vy cv vt cv c1st cfv c2nd cfv wceq vr cv eqid a1i oveq1d
      oteq123d eleq1d vy cv vt cv c1st cfv c2nd cfv wceq vt cv c1st cfv c1st
      cfv vr cv c2 cdiv co caddc co vy cv vr cv c2 cdiv co cotp vt cv c1st cfv
      c1st cfv vr cv c2 cdiv co caddc co vt cv c1st cfv c2nd cfv vr cv c2 cdiv
      co cotp cW vy cv vt cv c1st cfv c2nd cfv wceq vt cv c1st cfv c1st cfv vr
      cv c2 cdiv co caddc co vt cv c1st cfv c1st cfv vr cv c2 cdiv co caddc co
      vy cv vt cv c1st cfv c2nd cfv vr cv c2 cdiv co vr cv c2 cdiv co vy cv vt
      cv c1st cfv c2nd cfv wceq vt cv c1st cfv c1st cfv vt cv c1st cfv c1st
      cfv vr cv c2 cdiv co vr cv c2 cdiv co caddc vt cv c1st cfv c1st cfv vt
      cv c1st cfv c1st cfv wceq vy cv vt cv c1st cfv c2nd cfv wceq vt cv c1st
      cfv c1st cfv eqid a1i vy cv vt cv c1st cfv c2nd cfv wceq vr cv vr cv c2
      cdiv vr cv vr cv wceq vy cv vt cv c1st cfv c2nd cfv wceq vr cv eqid a1i
      oveq1d oveq12d vy cv vt cv c1st cfv c2nd cfv wceq id vy cv vt cv c1st
      cfv c2nd cfv wceq vr cv vr cv c2 cdiv vr cv vr cv wceq vy cv vt cv c1st
      cfv c2nd cfv wceq vr cv eqid a1i oveq1d oteq123d eleq1d orbi12d vy cv vt
      cv c1st cfv c2nd cfv wceq vt cv c1st cfv c1st cfv vy cv vr cv c2 cdiv co
      caddc co vr cv c2 cdiv co cotp cW wcel vt cv c1st cfv c1st cfv vt cv
      c1st cfv c2nd cfv vr cv c2 cdiv co caddc co vr cv c2 cdiv co cotp cW
      wcel vt cv c1st cfv c1st cfv vr cv c2 cdiv co caddc co vy cv vr cv c2
      cdiv co caddc co vr cv c2 cdiv co cotp cW wcel vt cv c1st cfv c1st cfv
      vr cv c2 cdiv co caddc co vt cv c1st cfv c2nd cfv vr cv c2 cdiv co caddc
      co vr cv c2 cdiv co cotp cW wcel vy cv vt cv c1st cfv c2nd cfv wceq vt
      cv c1st cfv c1st cfv vy cv vr cv c2 cdiv co caddc co vr cv c2 cdiv co
      cotp vt cv c1st cfv c1st cfv vt cv c1st cfv c2nd cfv vr cv c2 cdiv co
      caddc co vr cv c2 cdiv co cotp cW vy cv vt cv c1st cfv c2nd cfv wceq vt
      cv c1st cfv c1st cfv vt cv c1st cfv c1st cfv vy cv vr cv c2 cdiv co
      caddc co vt cv c1st cfv c2nd cfv vr cv c2 cdiv co caddc co vr cv c2 cdiv
      co vr cv c2 cdiv co vt cv c1st cfv c1st cfv vt cv c1st cfv c1st cfv wceq
      vy cv vt cv c1st cfv c2nd cfv wceq vt cv c1st cfv c1st cfv eqid a1i vy
      cv vt cv c1st cfv c2nd cfv wceq vy cv vt cv c1st cfv c2nd cfv vr cv c2
      cdiv co vr cv c2 cdiv co caddc vy cv vt cv c1st cfv c2nd cfv wceq id vy
      cv vt cv c1st cfv c2nd cfv wceq vr cv vr cv c2 cdiv vr cv vr cv wceq vy
      cv vt cv c1st cfv c2nd cfv wceq vr cv eqid a1i oveq1d oveq12d vy cv vt
      cv c1st cfv c2nd cfv wceq vr cv vr cv c2 cdiv vr cv vr cv wceq vy cv vt
      cv c1st cfv c2nd cfv wceq vr cv eqid a1i oveq1d oteq123d eleq1d vy cv vt
      cv c1st cfv c2nd cfv wceq vt cv c1st cfv c1st cfv vr cv c2 cdiv co caddc
      co vy cv vr cv c2 cdiv co caddc co vr cv c2 cdiv co cotp vt cv c1st cfv
      c1st cfv vr cv c2 cdiv co caddc co vt cv c1st cfv c2nd cfv vr cv c2 cdiv
      co caddc co vr cv c2 cdiv co cotp cW vy cv vt cv c1st cfv c2nd cfv wceq
      vt cv c1st cfv c1st cfv vr cv c2 cdiv co caddc co vt cv c1st cfv c1st
      cfv vr cv c2 cdiv co caddc co vy cv vr cv c2 cdiv co caddc co vt cv c1st
      cfv c2nd cfv vr cv c2 cdiv co caddc co vr cv c2 cdiv co vr cv c2 cdiv co
      vy cv vt cv c1st cfv c2nd cfv wceq vt cv c1st cfv c1st cfv vt cv c1st
      cfv c1st cfv vr cv c2 cdiv co vr cv c2 cdiv co caddc vt cv c1st cfv c1st
      cfv vt cv c1st cfv c1st cfv wceq vy cv vt cv c1st cfv c2nd cfv wceq vt
      cv c1st cfv c1st cfv eqid a1i vy cv vt cv c1st cfv c2nd cfv wceq vr cv
      vr cv c2 cdiv vr cv vr cv wceq vy cv vt cv c1st cfv c2nd cfv wceq vr cv
      eqid a1i oveq1d oveq12d vy cv vt cv c1st cfv c2nd cfv wceq vy cv vt cv
      c1st cfv c2nd cfv vr cv c2 cdiv co vr cv c2 cdiv co caddc vy cv vt cv
      c1st cfv c2nd cfv wceq id vy cv vt cv c1st cfv c2nd cfv wceq vr cv vr cv
      c2 cdiv vr cv vr cv wceq vy cv vt cv c1st cfv c2nd cfv wceq vr cv eqid
      a1i oveq1d oveq12d vy cv vt cv c1st cfv c2nd cfv wceq vr cv vr cv c2
      cdiv vr cv vr cv wceq vy cv vt cv c1st cfv c2nd cfv wceq vr cv eqid a1i
      oveq1d oteq123d eleq1d orbi12d orbi12d imbi12d vr cv vt cv c2nd cfv wceq
      vt cv c1st cfv c1st cfv vt cv c1st cfv c2nd cfv vr cv cotp cW wcel vt cv
      c1st cfv c1st cfv vt cv c1st cfv c2nd cfv vt cv c2nd cfv cotp cW wcel vt
      cv c1st cfv c1st cfv vt cv c1st cfv c2nd cfv vr cv c2 cdiv co cotp cW
      wcel vt cv c1st cfv c1st cfv vr cv c2 cdiv co caddc co vt cv c1st cfv
      c2nd cfv vr cv c2 cdiv co cotp cW wcel wo vt cv c1st cfv c1st cfv vt cv
      c1st cfv c2nd cfv vr cv c2 cdiv co caddc co vr cv c2 cdiv co cotp cW
      wcel vt cv c1st cfv c1st cfv vr cv c2 cdiv co caddc co vt cv c1st cfv
      c2nd cfv vr cv c2 cdiv co caddc co vr cv c2 cdiv co cotp cW wcel wo wo
      vt cv c1st cfv c1st cfv vt cv c1st cfv c2nd cfv vt cv c2nd cfv c2 cdiv
      co cotp cW wcel vt cv c1st cfv c1st cfv vt cv c2nd cfv c2 cdiv co caddc
      co vt cv c1st cfv c2nd cfv vt cv c2nd cfv c2 cdiv co cotp cW wcel wo vt
      cv c1st cfv c1st cfv vt cv c1st cfv c2nd cfv vt cv c2nd cfv c2 cdiv co
      caddc co vt cv c2nd cfv c2 cdiv co cotp cW wcel vt cv c1st cfv c1st cfv
      vt cv c2nd cfv c2 cdiv co caddc co vt cv c1st cfv c2nd cfv vt cv c2nd
      cfv c2 cdiv co caddc co vt cv c2nd cfv c2 cdiv co cotp cW wcel wo wo vr
      cv vt cv c2nd cfv wceq vt cv c1st cfv c1st cfv vt cv c1st cfv c2nd cfv
      vr cv cotp vt cv c1st cfv c1st cfv vt cv c1st cfv c2nd cfv vt cv c2nd
      cfv cotp cW vr cv vt cv c2nd cfv wceq vt cv c1st cfv c1st cfv vt cv c1st
      cfv c1st cfv vt cv c1st cfv c2nd cfv vt cv c1st cfv c2nd cfv vr cv vt cv
      c2nd cfv vt cv c1st cfv c1st cfv vt cv c1st cfv c1st cfv wceq vr cv vt
      cv c2nd cfv wceq vt cv c1st cfv c1st cfv eqid a1i vt cv c1st cfv c2nd
      cfv vt cv c1st cfv c2nd cfv wceq vr cv vt cv c2nd cfv wceq vt cv c1st
      cfv c2nd cfv eqid a1i vr cv vt cv c2nd cfv wceq id oteq123d eleq1d vr cv
      vt cv c2nd cfv wceq vt cv c1st cfv c1st cfv vt cv c1st cfv c2nd cfv vr
      cv c2 cdiv co cotp cW wcel vt cv c1st cfv c1st cfv vr cv c2 cdiv co
      caddc co vt cv c1st cfv c2nd cfv vr cv c2 cdiv co cotp cW wcel wo vt cv
      c1st cfv c1st cfv vt cv c1st cfv c2nd cfv vt cv c2nd cfv c2 cdiv co cotp
      cW wcel vt cv c1st cfv c1st cfv vt cv c2nd cfv c2 cdiv co caddc co vt cv
      c1st cfv c2nd cfv vt cv c2nd cfv c2 cdiv co cotp cW wcel wo vt cv c1st
      cfv c1st cfv vt cv c1st cfv c2nd cfv vr cv c2 cdiv co caddc co vr cv c2
      cdiv co cotp cW wcel vt cv c1st cfv c1st cfv vr cv c2 cdiv co caddc co
      vt cv c1st cfv c2nd cfv vr cv c2 cdiv co caddc co vr cv c2 cdiv co cotp
      cW wcel wo vt cv c1st cfv c1st cfv vt cv c1st cfv c2nd cfv vt cv c2nd
      cfv c2 cdiv co caddc co vt cv c2nd cfv c2 cdiv co cotp cW wcel vt cv
      c1st cfv c1st cfv vt cv c2nd cfv c2 cdiv co caddc co vt cv c1st cfv c2nd
      cfv vt cv c2nd cfv c2 cdiv co caddc co vt cv c2nd cfv c2 cdiv co cotp cW
      wcel wo vr cv vt cv c2nd cfv wceq vt cv c1st cfv c1st cfv vt cv c1st cfv
      c2nd cfv vr cv c2 cdiv co cotp cW wcel vt cv c1st cfv c1st cfv vt cv
      c1st cfv c2nd cfv vt cv c2nd cfv c2 cdiv co cotp cW wcel vt cv c1st cfv
      c1st cfv vr cv c2 cdiv co caddc co vt cv c1st cfv c2nd cfv vr cv c2 cdiv
      co cotp cW wcel vt cv c1st cfv c1st cfv vt cv c2nd cfv c2 cdiv co caddc
      co vt cv c1st cfv c2nd cfv vt cv c2nd cfv c2 cdiv co cotp cW wcel vr cv
      vt cv c2nd cfv wceq vt cv c1st cfv c1st cfv vt cv c1st cfv c2nd cfv vr
      cv c2 cdiv co cotp vt cv c1st cfv c1st cfv vt cv c1st cfv c2nd cfv vt cv
      c2nd cfv c2 cdiv co cotp cW vr cv vt cv c2nd cfv wceq vt cv c1st cfv
      c1st cfv vt cv c1st cfv c1st cfv vt cv c1st cfv c2nd cfv vt cv c1st cfv
      c2nd cfv vr cv c2 cdiv co vt cv c2nd cfv c2 cdiv co vt cv c1st cfv c1st
      cfv vt cv c1st cfv c1st cfv wceq vr cv vt cv c2nd cfv wceq vt cv c1st
      cfv c1st cfv eqid a1i vt cv c1st cfv c2nd cfv vt cv c1st cfv c2nd cfv
      wceq vr cv vt cv c2nd cfv wceq vt cv c1st cfv c2nd cfv eqid a1i vr cv vt
      cv c2nd cfv wceq vr cv vt cv c2nd cfv c2 cdiv vr cv vt cv c2nd cfv wceq
      id oveq1d oteq123d eleq1d vr cv vt cv c2nd cfv wceq vt cv c1st cfv c1st
      cfv vr cv c2 cdiv co caddc co vt cv c1st cfv c2nd cfv vr cv c2 cdiv co
      cotp vt cv c1st cfv c1st cfv vt cv c2nd cfv c2 cdiv co caddc co vt cv
      c1st cfv c2nd cfv vt cv c2nd cfv c2 cdiv co cotp cW vr cv vt cv c2nd cfv
      wceq vt cv c1st cfv c1st cfv vr cv c2 cdiv co caddc co vt cv c1st cfv
      c1st cfv vt cv c2nd cfv c2 cdiv co caddc co vt cv c1st cfv c2nd cfv vt
      cv c1st cfv c2nd cfv vr cv c2 cdiv co vt cv c2nd cfv c2 cdiv co vr cv vt
      cv c2nd cfv wceq vt cv c1st cfv c1st cfv vt cv c1st cfv c1st cfv vr cv
      c2 cdiv co vt cv c2nd cfv c2 cdiv co caddc vt cv c1st cfv c1st cfv vt cv
      c1st cfv c1st cfv wceq vr cv vt cv c2nd cfv wceq vt cv c1st cfv c1st cfv
      eqid a1i vr cv vt cv c2nd cfv wceq vr cv vt cv c2nd cfv c2 cdiv vr cv vt
      cv c2nd cfv wceq id oveq1d oveq12d vt cv c1st cfv c2nd cfv vt cv c1st
      cfv c2nd cfv wceq vr cv vt cv c2nd cfv wceq vt cv c1st cfv c2nd cfv eqid
      a1i vr cv vt cv c2nd cfv wceq vr cv vt cv c2nd cfv c2 cdiv vr cv vt cv
      c2nd cfv wceq id oveq1d oteq123d eleq1d orbi12d vr cv vt cv c2nd cfv
      wceq vt cv c1st cfv c1st cfv vt cv c1st cfv c2nd cfv vr cv c2 cdiv co
      caddc co vr cv c2 cdiv co cotp cW wcel vt cv c1st cfv c1st cfv vt cv
      c1st cfv c2nd cfv vt cv c2nd cfv c2 cdiv co caddc co vt cv c2nd cfv c2
      cdiv co cotp cW wcel vt cv c1st cfv c1st cfv vr cv c2 cdiv co caddc co
      vt cv c1st cfv c2nd cfv vr cv c2 cdiv co caddc co vr cv c2 cdiv co cotp
      cW wcel vt cv c1st cfv c1st cfv vt cv c2nd cfv c2 cdiv co caddc co vt cv
      c1st cfv c2nd cfv vt cv c2nd cfv c2 cdiv co caddc co vt cv c2nd cfv c2
      cdiv co cotp cW wcel vr cv vt cv c2nd cfv wceq vt cv c1st cfv c1st cfv
      vt cv c1st cfv c2nd cfv vr cv c2 cdiv co caddc co vr cv c2 cdiv co cotp
      vt cv c1st cfv c1st cfv vt cv c1st cfv c2nd cfv vt cv c2nd cfv c2 cdiv
      co caddc co vt cv c2nd cfv c2 cdiv co cotp cW vr cv vt cv c2nd cfv wceq
      vt cv c1st cfv c1st cfv vt cv c1st cfv c1st cfv vt cv c1st cfv c2nd cfv
      vr cv c2 cdiv co caddc co vt cv c1st cfv c2nd cfv vt cv c2nd cfv c2 cdiv
      co caddc co vr cv c2 cdiv co vt cv c2nd cfv c2 cdiv co vt cv c1st cfv
      c1st cfv vt cv c1st cfv c1st cfv wceq vr cv vt cv c2nd cfv wceq vt cv
      c1st cfv c1st cfv eqid a1i vr cv vt cv c2nd cfv wceq vt cv c1st cfv c2nd
      cfv vt cv c1st cfv c2nd cfv vr cv c2 cdiv co vt cv c2nd cfv c2 cdiv co
      caddc vt cv c1st cfv c2nd cfv vt cv c1st cfv c2nd cfv wceq vr cv vt cv
      c2nd cfv wceq vt cv c1st cfv c2nd cfv eqid a1i vr cv vt cv c2nd cfv wceq
      vr cv vt cv c2nd cfv c2 cdiv vr cv vt cv c2nd cfv wceq id oveq1d oveq12d
      vr cv vt cv c2nd cfv wceq vr cv vt cv c2nd cfv c2 cdiv vr cv vt cv c2nd
      cfv wceq id oveq1d oteq123d eleq1d vr cv vt cv c2nd cfv wceq vt cv c1st
      cfv c1st cfv vr cv c2 cdiv co caddc co vt cv c1st cfv c2nd cfv vr cv c2
      cdiv co caddc co vr cv c2 cdiv co cotp vt cv c1st cfv c1st cfv vt cv
      c2nd cfv c2 cdiv co caddc co vt cv c1st cfv c2nd cfv vt cv c2nd cfv c2
      cdiv co caddc co vt cv c2nd cfv c2 cdiv co cotp cW vr cv vt cv c2nd cfv
      wceq vt cv c1st cfv c1st cfv vr cv c2 cdiv co caddc co vt cv c1st cfv
      c1st cfv vt cv c2nd cfv c2 cdiv co caddc co vt cv c1st cfv c2nd cfv vr
      cv c2 cdiv co caddc co vt cv c1st cfv c2nd cfv vt cv c2nd cfv c2 cdiv co
      caddc co vr cv c2 cdiv co vt cv c2nd cfv c2 cdiv co vr cv vt cv c2nd cfv
      wceq vt cv c1st cfv c1st cfv vt cv c1st cfv c1st cfv vr cv c2 cdiv co vt
      cv c2nd cfv c2 cdiv co caddc vt cv c1st cfv c1st cfv vt cv c1st cfv c1st
      cfv wceq vr cv vt cv c2nd cfv wceq vt cv c1st cfv c1st cfv eqid a1i vr
      cv vt cv c2nd cfv wceq vr cv vt cv c2nd cfv c2 cdiv vr cv vt cv c2nd cfv
      wceq id oveq1d oveq12d vr cv vt cv c2nd cfv wceq vt cv c1st cfv c2nd cfv
      vt cv c1st cfv c2nd cfv vr cv c2 cdiv co vt cv c2nd cfv c2 cdiv co caddc
      vt cv c1st cfv c2nd cfv vt cv c1st cfv c2nd cfv wceq vr cv vt cv c2nd
      cfv wceq vt cv c1st cfv c2nd cfv eqid a1i vr cv vt cv c2nd cfv wceq vr
      cv vt cv c2nd cfv c2 cdiv vr cv vt cv c2nd cfv wceq id oveq1d oveq12d vr
      cv vt cv c2nd cfv wceq vr cv vt cv c2nd cfv c2 cdiv vr cv vt cv c2nd cfv
      wceq id oveq1d oteq123d eleq1d orbi12d orbi12d imbi12d wph vx cv vy cv
      vr cv cotp cW wcel vx cv vy cv vr cv c2 cdiv co cotp cW wcel vx cv vr cv
      c2 cdiv co caddc co vy cv vr cv c2 cdiv co cotp cW wcel wo vx cv vy cv
      vr cv c2 cdiv co caddc co vr cv c2 cdiv co cotp cW wcel vx cv vr cv c2
      cdiv co caddc co vy cv vr cv c2 cdiv co caddc co vr cv c2 cdiv co cotp
      cW wcel wo wo wi vr crp wral vy cr wral vx cr wral vt cv cr cr cxp crp
      cxp cW cin wcel wph vx cv vy cv vr cv cotp cW wcel vx cv vy cv vr cv c2
      cdiv co cotp cW wcel vx cv vr cv c2 cdiv co caddc co vy cv vr cv c2 cdiv
      co cotp cW wcel wo vx cv vy cv vr cv c2 cdiv co caddc co vr cv c2 cdiv
      co cotp cW wcel vx cv vr cv c2 cdiv co caddc co vy cv vr cv c2 cdiv co
      caddc co vr cv c2 cdiv co cotp cW wcel wo wo wi vr crp wral vy cr wral
      vx cr wph vx cv cr wcel wa vx cv vy cv vr cv cotp cW wcel vx cv vy cv vr
      cv c2 cdiv co cotp cW wcel vx cv vr cv c2 cdiv co caddc co vy cv vr cv
      c2 cdiv co cotp cW wcel wo vx cv vy cv vr cv c2 cdiv co caddc co vr cv
      c2 cdiv co cotp cW wcel vx cv vr cv c2 cdiv co caddc co vy cv vr cv c2
      cdiv co caddc co vr cv c2 cdiv co cotp cW wcel wo wo wi vr crp wral vy
      cr wph vx cv cr wcel wa vy cv cr wcel wa vx cv vy cv vr cv cotp cW wcel
      vx cv vy cv vr cv c2 cdiv co cotp cW wcel vx cv vr cv c2 cdiv co caddc
      co vy cv vr cv c2 cdiv co cotp cW wcel wo vx cv vy cv vr cv c2 cdiv co
      caddc co vr cv c2 cdiv co cotp cW wcel vx cv vr cv c2 cdiv co caddc co
      vy cv vr cv c2 cdiv co caddc co vr cv c2 cdiv co cotp cW wcel wo wo wi
      vr crp wph vx cv cr wcel wa vy cv cr wcel wa vr cv crp wcel wa wph vx cv
      cr wcel vy cv cr wcel vr cv crp wcel w3a wa vx cv vy cv vr cv cotp cW
      wcel vx cv vy cv vr cv c2 cdiv co cotp cW wcel vx cv vr cv c2 cdiv co
      caddc co vy cv vr cv c2 cdiv co cotp cW wcel wo vx cv vy cv vr cv c2
      cdiv co caddc co vr cv c2 cdiv co cotp cW wcel vx cv vr cv c2 cdiv co
      caddc co vy cv vr cv c2 cdiv co caddc co vr cv c2 cdiv co cotp cW wcel
      wo wo wi wph vx cv cr wcel wa vy cv cr wcel wa vr cv crp wcel wa wph vx
      cv cr wcel vy cv cr wcel vr cv crp wcel w3a wph vx cv cr wcel wa vy cv
      cr wcel wa wph vr cv crp wcel wph vx cv cr wcel wa wph vy cv cr wcel wph
      vx cv cr wcel simpl adantr adantr wph vx cv cr wcel wa vy cv cr wcel wa
      vr cv crp wcel wa vx cv cr wcel vy cv cr wcel vr cv crp wcel wph vx cv
      cr wcel wa vy cv cr wcel wa vx cv cr wcel vr cv crp wcel wph vx cv cr
      wcel wa vx cv cr wcel vy cv cr wcel wph vx cv cr wcel simpr adantr
      adantr wph vx cv cr wcel wa vy cv cr wcel wa vy cv cr wcel vr cv crp
      wcel wph vx cv cr wcel wa vy cv cr wcel simpr adantr wph vx cv cr wcel
      wa vy cv cr wcel wa vr cv crp wcel simpr 3jca jca rmgourschildren.1 syl
      ralrimiva ralrimiva ralrimiva adantr wph vt cv cr cr cxp crp cxp cW cin
      wcel wa vt cv c1st cfv c1st cfv cr wcel vt cv c1st cfv c2nd cfv cr wcel
      vt cv c2nd cfv crp wcel wph vt cv cr cr cxp crp cxp cW cin wcel wa vt cv
      cW wph vt cv cr cr cxp crp cxp cW cin wcel simpr rmgourstype simp1d wph
      vt cv cr cr cxp crp cxp cW cin wcel wa vt cv c1st cfv c1st cfv cr wcel
      vt cv c1st cfv c2nd cfv cr wcel vt cv c2nd cfv crp wcel wph vt cv cr cr
      cxp crp cxp cW cin wcel wa vt cv cW wph vt cv cr cr cxp crp cxp cW cin
      wcel simpr rmgourstype simp2d wph vt cv cr cr cxp crp cxp cW cin wcel wa
      vt cv c1st cfv c1st cfv cr wcel vt cv c1st cfv c2nd cfv cr wcel vt cv
      c2nd cfv crp wcel wph vt cv cr cr cxp crp cxp cW cin wcel wa vt cv cW
      wph vt cv cr cr cxp crp cxp cW cin wcel simpr rmgourstype simp3d rspc3dv
      mpd rmgoursone ralrimiva $.
$}

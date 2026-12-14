${
  rmexarg.1 $e |- ( ph -> Y e. CC ) $.
  rmexarg.2 $e |- ( ph -> Y =/= 0 ) $.
  $( The conjugate of the direction of a nonzero complex number is complex. $)
  rmexargcl $p |- ( ph -> ( * ` ( Y / ( abs ` Y ) ) ) e. CC ) $=
    wph cY cY cabs cfv cdiv co wph cY cY cabs cfv rmexarg.1 wph cY cabs cfv
      wph cY rmexarg.1 abscld recnd wph cY rmexarg.1 rmexarg.2 absne0d divcld
      cjcld $.
  $( Its modulus is one. $)
  rmexarg $p |- ( ph -> ( abs ` ( * ` ( Y / ( abs ` Y ) ) ) ) = 1 ) $=
    wph cY cY cabs cfv cdiv co ccj cfv cabs cfv cY cY cabs cfv cdiv co cabs
      cfv c1 wph cY cY cabs cfv cdiv co wph cY cY cabs cfv rmexarg.1 wph cY
      cabs cfv wph cY rmexarg.1 abscld recnd wph cY rmexarg.1 rmexarg.2
      absne0d divcld abscjd wph cY cY cabs cfv cdiv co cabs cfv cY cabs cfv cY
      cabs cfv cabs cfv cdiv co cY cabs cfv cY cabs cfv cdiv co c1 wph cY cY
      cabs cfv rmexarg.1 wph cY cabs cfv wph cY rmexarg.1 abscld recnd wph cY
      rmexarg.1 rmexarg.2 absne0d absdivd wph cY cabs cfv cabs cfv cY cabs cfv
      cY cabs cfv cdiv wph cY cc wcel cY cabs cfv cabs cfv cY cabs cfv wceq
      rmexarg.1 cY absidm syl oveq2d wph cY cabs cfv wph cY cabs cfv wph cY
      rmexarg.1 abscld recnd wph cY rmexarg.1 rmexarg.2 absne0d dividd 3eqtrd
      eqtrd $.
$}

${
  rmexbl.1 $e |- ( ph -> T e. RR ) $.
  rmexbl.2 $e |- ( ph -> 0 <_ T ) $.
  rmexbl.3 $e |- ( ph -> T < 1 ) $.
  rmexbl.4 $e |- ( ph -> D e. CC ) $.
  rmexbl.5 $e |- ( ph -> ( abs ` D ) = 1 ) $.
  rmexbl.6 $e |- ( ph -> Z e. CC ) $.
  rmexbl.7 $e |- ( ph -> ( abs ` Z ) < 1 ) $.
  rmexblw.1 $e |- ( ph -> 0 < ( abs ` W ) ) $.
  rmexblw.2 $e |- ( ph -> W = ( Z x. ( ( T - ( D x. Z ) ) / ( 1 - ( T x. ( D
    x. Z ) ) ) ) ) ) $.
  $( Lifting a nonzero value W through a normalized quadratic Blaschke product
    strictly increases modulus. Nonvanishing of the lift follows from the weak
    contraction. $)
  rmexbl $p |- ( ph -> ( abs ` W ) < ( abs ` Z ) ) $=
    wph cW cabs cfv cZ cT cD cZ cmul co cmin co c1 cT cD cZ cmul co cmul co
      cmin co cdiv co cmul co cabs cfv cZ cabs cfv clt wph cW cZ cT cD cZ cmul
      co cmin co c1 cT cD cZ cmul co cmul co cmin co cdiv co cmul co cabs
      rmexblw.2 fveq2d wph cD cT cZ rmexbl.1 rmexbl.2 rmexbl.3 rmexbl.4
      rmexbl.5 rmexbl.6 rmexbl.7 wph cZ cc0 wne cc0 cZ cabs cfv clt wbr wph
      cc0 cZ cT cD cZ cmul co cmin co c1 cT cD cZ cmul co cmul co cmin co cdiv
      co cmul co cabs cfv cZ cabs cfv wph 0red wph cZ cT cD cZ cmul co cmin co
      c1 cT cD cZ cmul co cmul co cmin co cdiv co cmul co wph cD cT cZ
      rmexbl.1 rmexbl.2 rmexbl.3 rmexbl.4 rmexbl.5 rmexbl.6 rmexbl.7 rmblcl
      abscld wph cZ rmexbl.6 abscld wph cc0 cW cabs cfv cZ cT cD cZ cmul co
      cmin co c1 cT cD cZ cmul co cmul co cmin co cdiv co cmul co cabs cfv clt
      rmexblw.1 wph cW cZ cT cD cZ cmul co cmin co c1 cT cD cZ cmul co cmul co
      cmin co cdiv co cmul co cabs rmexblw.2 fveq2d breqtrd wph cD cT cZ
      rmexbl.1 rmexbl.2 rmexbl.3 rmexbl.4 rmexbl.5 rmexbl.6 rmexbl.7 rmblas
      ltletrd wph cZ cc wcel cZ cc0 wne cc0 cZ cabs cfv clt wbr wb rmexbl.6 cZ
      absgt0 syl mpbird rmblstr eqbrtrd $.
$}

${
  rmexlift.1 $e |- ( ph -> Y e. CC ) $.
  rmexlift.2 $e |- ( ph -> Y =/= 0 ) $.
  rmexlift.3 $e |- ( ph -> ( abs ` Y ) < 1 ) $.
  rmexlift.4 $e |- ( ph -> Z e. CC ) $.
  rmexlift.5 $e |- ( ph -> ( abs ` Z ) < 1 ) $.
  rmexlift.6 $e |- ( ph -> 0 < ( abs ` W ) ) $.
  rmexlift.7 $e |- ( ph -> W = ( Z x. ( ( ( ( 2 x. ( sqrt ` ( abs ` Y ) ) ) /
    ( 1 + ( abs ` Y ) ) ) - ( ( * ` ( Y / ( abs ` Y ) ) ) x. Z ) ) / ( 1 - ( (
    ( 2 x. ( sqrt ` ( abs ` Y ) ) ) / ( 1 + ( abs ` Y ) ) ) x. ( ( * ` ( Y / (
    abs ` Y ) ) ) x. Z ) ) ) ) ) ) $.
  $( The explicit parameter and phase of the omitted value Y give strict gain
    at the second marked point, assuming the lift equation at that point. $)
  rmexlift $p |- ( ph -> ( abs ` W ) < ( abs ` Z ) ) $=
    wph cY cY cabs cfv cdiv co ccj cfv c2 cY cabs cfv csqrt cfv cmul co c1 cY
      cabs cfv caddc co cdiv co cW cZ wph cY cabs cfv wph cY rmexlift.1 abscld
      wph cY cabs cfv wph cY rmexlift.1 rmexlift.2 absrpcld rpgt0d rmexlift.3
      rmrtre wph cc0 c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co
      cdiv co wph 0red wph cY cabs cfv wph cY rmexlift.1 abscld wph cY cabs
      cfv wph cY rmexlift.1 rmexlift.2 absrpcld rpgt0d rmexlift.3 rmrtre wph
      cY cabs cfv wph cY rmexlift.1 abscld wph cY cabs cfv wph cY rmexlift.1
      rmexlift.2 absrpcld rpgt0d rmexlift.3 rmrtpos ltled wph cY cabs cfv wph
      cY rmexlift.1 abscld wph cY cabs cfv wph cY rmexlift.1 rmexlift.2
      absrpcld rpgt0d rmexlift.3 rmrate wph cY rmexlift.1 rmexlift.2 rmexargcl
      wph cY rmexlift.1 rmexlift.2 rmexarg rmexlift.4 rmexlift.5 rmexlift.6
      rmexlift.7 rmexbl $.
$}

${
  $d z Z $.
  rmexdisk.def $e |- B = { z e. CC | ( abs ` z ) < 1 } $.
  rmexdisk.mem $e |- ( ph -> Z e. B ) $.
  $( Unpack membership in the open unit disk. $)
  rmexdisk $p |- ( ph -> ( Z e. CC /\ ( abs ` Z ) < 1 ) ) $=
    wph cZ cB wcel cZ cc wcel cZ cabs cfv c1 clt wbr wa rmexdisk.mem vz cv
      cabs cfv c1 clt wbr cZ cabs cfv c1 clt wbr vz cZ cc cB vz cv cZ wceq vz
      cv cabs cfv cZ cabs cfv c1 clt vz cv cZ cabs fveq2 breq1d rmexdisk.def
      elrab2 sylib $.
$}

${
  $d h C $.
  $d h F $.
  $d h X $.
  rmexval.def $e |- M = ( h e. C |-> ( abs ` ( h ` X ) ) ) $.
  rmexval.mem $e |- ( ph -> F e. C ) $.
  $( Evaluate the modulus functional at the second marked point X. $)
  rmexval $p |- ( ph -> ( M ` F ) = ( abs ` ( F ` X ) ) ) $=
    wph cF cC wcel cF cM cfv cX cF cfv cabs cfv wceq rmexval.mem vh cF cX vh
      cv cfv cabs cfv cX cF cfv cabs cfv cC cM vh cv cF wceq cX vh cv cfv cX
      cF cfv cabs cX vh cv cF fveq1 fveq2d rmexval.def cX cF cfv cabs fvex
      fvmpt syl $.
$}

${
  $d h C $.
  $d h X $.
  $d h H $.
  $d g X $.
  $d g C $.
  $d g B $.
  $d g H $.
  $d z H $.
  $d z X $.
  rmexpos.def $e |- B = { z e. CC | ( abs ` z ) < 1 } $.
  rmexpos.read $e |- M = ( h e. C |-> ( abs ` ( h ` X ) ) ) $.
  rmexpos.mem $e |- ( ph -> H e. C ) $.
  rmexpos.ne $e |- ( ph -> ( H ` X ) =/= 0 ) $.
  rmexpos.all $e |- ( ph -> A. g e. C ( g ` X ) e. B ) $.
  $( A single nonzero evaluation supplies the positive test value. $)
  rmexpos $p |- ( ph -> 0 < ( M ` H ) ) $=
    wph cc0 cX cH cfv cabs cfv cH cM cfv clt wph cX cH cfv cabs cfv wph cX cH
      cfv wph cX cH cfv cc wcel cX cH cfv cabs cfv c1 clt wbr wph vz cB cX cH
      cfv rmexpos.def wph cX vg cv cfv cB wcel cX cH cfv cB wcel vg cC cH vg
      cv cH wceq cX vg cv cfv cX cH cfv cB cX vg cv cH fveq1 eleq1d
      rmexpos.all rmexpos.mem rspcdva rmexdisk simpld rmexpos.ne absrpcld
      rpgt0d wph cC vh cH cM cX rmexpos.read rmexpos.mem rmexval breqtrrd $.
$}

${
  $d h ph $.
  $d h C $.
  $d h X $.
  $d h g $.
  $d h z $.
  $d g X $.
  $d g C $.
  $d g B $.
  $d z X $.
  rmexbnd.def $e |- B = { z e. CC | ( abs ` z ) < 1 } $.
  rmexbnd.read $e |- M = ( h e. C |-> ( abs ` ( h ` X ) ) ) $.
  rmexbnd.all $e |- ( ph -> A. g e. C ( g ` X ) e. B ) $.
  $( The second-point modulus of a disk-valued family takes values in the
    closed unit interval. $)
  rmexbnd $p |- ( ph -> M : C --> ( 0 [,] 1 ) ) $=
    wph vh cC cX vh cv cfv cabs cfv cc0 c1 cicc co cM wph vh cv cC wcel wa cX
      vh cv cfv cabs cfv cr wcel cc0 cX vh cv cfv cabs cfv cle wbr cX vh cv
      cfv cabs cfv c1 cle wbr w3a cX vh cv cfv cabs cfv cc0 c1 cicc co wcel
      wph vh cv cC wcel wa cX vh cv cfv cabs cfv cr wcel cc0 cX vh cv cfv cabs
      cfv cle wbr cX vh cv cfv cabs cfv c1 cle wbr wph vh cv cC wcel wa cX vh
      cv cfv wph vh cv cC wcel wa cX vh cv cfv cc wcel cX vh cv cfv cabs cfv
      c1 clt wbr wph vh cv cC wcel wa vz cB cX vh cv cfv rmexbnd.def wph vh cv
      cC wcel wa cX vg cv cfv cB wcel cX vh cv cfv cB wcel vg cC vh cv vg cv
      vh cv wceq cX vg cv cfv cX vh cv cfv cB cX vg cv vh cv fveq1 eleq1d wph
      cX vg cv cfv cB wcel vg cC wral vh cv cC wcel rmexbnd.all adantr wph vh
      cv cC wcel simpr rspcdva rmexdisk simpld abscld wph vh cv cC wcel wa cX
      vh cv cfv wph vh cv cC wcel wa cX vh cv cfv cc wcel cX vh cv cfv cabs
      cfv c1 clt wbr wph vh cv cC wcel wa vz cB cX vh cv cfv rmexbnd.def wph
      vh cv cC wcel wa cX vg cv cfv cB wcel cX vh cv cfv cB wcel vg cC vh cv
      vg cv vh cv wceq cX vg cv cfv cX vh cv cfv cB cX vg cv vh cv fveq1
      eleq1d wph cX vg cv cfv cB wcel vg cC wral vh cv cC wcel rmexbnd.all
      adantr wph vh cv cC wcel simpr rspcdva rmexdisk simpld absge0d wph vh cv
      cC wcel wa cX vh cv cfv cabs cfv c1 wph vh cv cC wcel wa cX vh cv cfv
      wph vh cv cC wcel wa cX vh cv cfv cc wcel cX vh cv cfv cabs cfv c1 clt
      wbr wph vh cv cC wcel wa vz cB cX vh cv cfv rmexbnd.def wph vh cv cC
      wcel wa cX vg cv cfv cB wcel cX vh cv cfv cB wcel vg cC vh cv vg cv vh
      cv wceq cX vg cv cfv cX vh cv cfv cB cX vg cv vh cv fveq1 eleq1d wph cX
      vg cv cfv cB wcel vg cC wral vh cv cC wcel rmexbnd.all adantr wph vh cv
      cC wcel simpr rspcdva rmexdisk simpld abscld wph vh cv cC wcel wa 1red
      wph vh cv cC wcel wa cX vh cv cfv cc wcel cX vh cv cfv cabs cfv c1 clt
      wbr wph vh cv cC wcel wa vz cB cX vh cv cfv rmexbnd.def wph vh cv cC
      wcel wa cX vg cv cfv cB wcel cX vh cv cfv cB wcel vg cC vh cv vg cv vh
      cv wceq cX vg cv cfv cX vh cv cfv cB cX vg cv vh cv fveq1 eleq1d wph cX
      vg cv cfv cB wcel vg cC wral vh cv cC wcel rmexbnd.all adantr wph vh cv
      cC wcel simpr rspcdva rmexdisk simprd ltled 3jca cX vh cv cfv cabs cfv
      elicc01 sylibr rmexbnd.read fmptd $.
$}

${
  $d h C $.
  $d h X $.
  $d h F $.
  $d h G $.
  $d z Y $.
  $d z G $.
  $d z X $.
  rmexpt.def $e |- B = { z e. CC | ( abs ` z ) < 1 } $.
  rmexpt.read $e |- M = ( h e. C |-> ( abs ` ( h ` X ) ) ) $.
  rmexpt.1 $e |- ( ph -> F e. C ) $.
  rmexpt.2 $e |- ( ph -> G e. C ) $.
  rmexpt.3 $e |- ( ph -> ( G ` X ) e. B ) $.
  rmexpt.4 $e |- ( ph -> 0 e. ran F ) $.
  rmexpt.5 $e |- ( ph -> Y e. ( B \ ran F ) ) $.
  rmexpt.6 $e |- ( ph -> 0 < ( M ` F ) ) $.
  rmexpt.7 $e |- ( ph -> ( F ` X ) = ( ( G ` X ) x. ( ( ( ( 2 x. ( sqrt ` (
    abs ` Y ) ) ) / ( 1 + ( abs ` Y ) ) ) - ( ( * ` ( Y / ( abs ` Y ) ) ) x. (
    G ` X ) ) ) / ( 1 - ( ( ( 2 x. ( sqrt ` ( abs ` Y ) ) ) / ( 1 + ( abs ` Y
    ) ) ) x. ( ( * ` ( Y / ( abs ` Y ) ) ) x. ( G ` X ) ) ) ) ) ) ) $.
  $( If zero is in the range of F, the omitted Y is nonzero. A candidate G
    solving the single lift equation at X strictly improves the modulus
    functional. $)
  rmexpt $p |- ( ph -> ( M ` F ) < ( M ` G ) ) $=
    wph cF cM cfv cG cM cfv clt wbr cX cF cfv cabs cfv cX cG cfv cabs cfv clt
      wbr wph cX cF cfv cY cX cG cfv wph cY cc wcel cY cabs cfv c1 clt wbr wph
      vz cB cY rmexpt.def wph cY cB cF crn rmexpt.5 eldifad rmexdisk simpld
      wph cc0 cY wph cc0 cF crn wcel cY cF crn wcel wn cc0 cY wne rmexpt.4 wph
      cY cB cF crn rmexpt.5 eldifbd cc0 cY cF crn nelne2 syl2anc necomd wph cY
      cc wcel cY cabs cfv c1 clt wbr wph vz cB cY rmexpt.def wph cY cB cF crn
      rmexpt.5 eldifad rmexdisk simprd wph cX cG cfv cc wcel cX cG cfv cabs
      cfv c1 clt wbr wph vz cB cX cG cfv rmexpt.def rmexpt.3 rmexdisk simpld
      wph cX cG cfv cc wcel cX cG cfv cabs cfv c1 clt wbr wph vz cB cX cG cfv
      rmexpt.def rmexpt.3 rmexdisk simprd wph cc0 cF cM cfv cX cF cfv cabs cfv
      clt rmexpt.6 wph cC vh cF cM cX rmexpt.read rmexpt.1 rmexval breqtrd
      rmexpt.7 rmexlift wph cF cM cfv cX cF cfv cabs cfv cG cM cfv cX cG cfv
      cabs cfv clt wph cC vh cF cM cX rmexpt.read rmexpt.1 rmexval wph cC vh
      cG cM cX rmexpt.read rmexpt.2 rmexval breq12d mpbird $.
$}

${
  $d h C $.
  $d h X $.
  $d h F $.
  $d h g $.
  $d z Y $.
  $d z g $.
  $d z X $.
  $d g ph $.
  rmexstep.def $e |- B = { z e. CC | ( abs ` z ) < 1 } $.
  rmexstep.read $e |- M = ( h e. C |-> ( abs ` ( h ` X ) ) ) $.
  rmexstep.1 $e |- ( ph -> F e. C ) $.
  rmexstep.2 $e |- ( ph -> 0 < ( M ` F ) ) $.
  rmexstep.3 $e |- ( ph -> 0 e. ran F ) $.
  rmexstep.4 $e |- ( ph -> Y e. ( B \ ran F ) ) $.
  rmexstep.5 $e |- ( ph -> A. g e. C ( g ` X ) e. B ) $.
  rmexstep.6 $e |- ( ph -> E. g e. C ( F ` X ) = ( ( g ` X ) x. ( ( ( ( 2 x. (
    sqrt ` ( abs ` Y ) ) ) / ( 1 + ( abs ` Y ) ) ) - ( ( * ` ( Y / ( abs ` Y )
    ) ) x. ( g ` X ) ) ) / ( 1 - ( ( ( 2 x. ( sqrt ` ( abs ` Y ) ) ) / ( 1 + (
    abs ` Y ) ) ) x. ( ( * ` ( Y / ( abs ` Y ) ) ) x. ( g ` X ) ) ) ) ) ) ) $.
  $( Transfer the existential witness of a lift at X to an existential witness
    of strict improvement in C. No derivative comparison is used. $)
  rmexstep $p |- ( ph -> E. g e. C ( M ` F ) < ( M ` g ) ) $=
    wph cX cF cfv cX vg cv cfv c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv
      caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv cX vg cv cfv cmul co
      cmin co c1 c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv
      co cY cY cabs cfv cdiv co ccj cfv cX vg cv cfv cmul co cmul co cmin co
      cdiv co cmul co wceq cF cM cfv vg cv cM cfv clt wbr vg cC wph vg cv cC
      wcel wa cX cF cfv cX vg cv cfv c2 cY cabs cfv csqrt cfv cmul co c1 cY
      cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv cX vg cv cfv
      cmul co cmin co c1 c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc
      co cdiv co cY cY cabs cfv cdiv co ccj cfv cX vg cv cfv cmul co cmul co
      cmin co cdiv co cmul co wceq wa vz cB cC vh cF vg cv cM cX cY
      rmexstep.def rmexstep.read wph cF cC wcel vg cv cC wcel cX cF cfv cX vg
      cv cfv c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co
      cY cY cabs cfv cdiv co ccj cfv cX vg cv cfv cmul co cmin co c1 c2 cY
      cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs
      cfv cdiv co ccj cfv cX vg cv cfv cmul co cmul co cmin co cdiv co cmul co
      wceq rmexstep.1 ad2antrr wph vg cv cC wcel cX cF cfv cX vg cv cfv c2 cY
      cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs
      cfv cdiv co ccj cfv cX vg cv cfv cmul co cmin co c1 c2 cY cabs cfv csqrt
      cfv cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj
      cfv cX vg cv cfv cmul co cmul co cmin co cdiv co cmul co wceq simplr wph
      vg cv cC wcel wa cX vg cv cfv cB wcel cX cF cfv cX vg cv cfv c2 cY cabs
      cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs cfv
      cdiv co ccj cfv cX vg cv cfv cmul co cmin co c1 c2 cY cabs cfv csqrt cfv
      cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv
      cX vg cv cfv cmul co cmul co cmin co cdiv co cmul co wceq wph cX vg cv
      cfv cB wcel vg cC rmexstep.5 r19.21bi adantr wph cc0 cF crn wcel vg cv
      cC wcel cX cF cfv cX vg cv cfv c2 cY cabs cfv csqrt cfv cmul co c1 cY
      cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv cX vg cv cfv
      cmul co cmin co c1 c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc
      co cdiv co cY cY cabs cfv cdiv co ccj cfv cX vg cv cfv cmul co cmul co
      cmin co cdiv co cmul co wceq rmexstep.3 ad2antrr wph cY cB cF crn cdif
      wcel vg cv cC wcel cX cF cfv cX vg cv cfv c2 cY cabs cfv csqrt cfv cmul
      co c1 cY cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv cX vg
      cv cfv cmul co cmin co c1 c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs
      cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv cX vg cv cfv cmul co
      cmul co cmin co cdiv co cmul co wceq rmexstep.4 ad2antrr wph cc0 cF cM
      cfv clt wbr vg cv cC wcel cX cF cfv cX vg cv cfv c2 cY cabs cfv csqrt
      cfv cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj
      cfv cX vg cv cfv cmul co cmin co c1 c2 cY cabs cfv csqrt cfv cmul co c1
      cY cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv cX vg cv cfv
      cmul co cmul co cmin co cdiv co cmul co wceq rmexstep.2 ad2antrr wph vg
      cv cC wcel wa cX cF cfv cX vg cv cfv c2 cY cabs cfv csqrt cfv cmul co c1
      cY cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv cX vg cv cfv
      cmul co cmin co c1 c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc
      co cdiv co cY cY cabs cfv cdiv co ccj cfv cX vg cv cfv cmul co cmul co
      cmin co cdiv co cmul co wceq simpr rmexpt rmexstep.6 reximddv3 $.
$}

${
  $d f ph $.
  $d f C $.
  $d f M $.
  $d f g $.
  $d f h $.
  $d g ph $.
  $d g B $.
  $d g C $.
  $d g H $.
  $d g M $.
  $d g X $.
  $d g h $.
  $d g z $.
  $d h C $.
  $d h H $.
  $d h X $.
  $d z H $.
  $d z X $.
  $d z y $.
  $d y ph $.
  $d y B $.
  $d y f $.
  $d y C $.
  $d y M $.
  $d y g $.
  $d h ph $.
  $d h z $.
  rmex2cl.def $e |- B = { z e. CC | ( abs ` z ) < 1 } $.
  rmex2cl.read $e |- M = ( h e. C |-> ( abs ` ( h ` X ) ) ) $.
  rmex2cl.cl $e |- ( ph -> ran M e. ( Clsd ` ( topGen ` ran (,) ) ) ) $.
  rmex2cl.mem $e |- ( ph -> H e. C ) $.
  rmex2cl.nonzero $e |- ( ph -> ( H ` X ) =/= 0 ) $.
  rmex2cl.all $e |- ( ph -> A. g e. C ( g ` X ) e. B ) $.
  rmex2cl.inj $e |- ( ( ( ph /\ f e. C ) /\ 0 < ( M ` f ) ) -> f : A -1-1-> B
    ) $.
  rmex2cl.zero $e |- ( ( ( ph /\ f e. C ) /\ 0 < ( M ` f ) ) -> 0 e. ran f )
    $.
  rmex2cl.lift $e |- ( ( ( ( ph /\ f e. C ) /\ 0 < ( M ` f ) ) /\ y e. ( B \
    ran f ) ) -> E. g e. C ( f ` X ) = ( ( g ` X ) x. ( ( ( ( 2 x. ( sqrt ` (
    abs ` y ) ) ) / ( 1 + ( abs ` y ) ) ) - ( ( * ` ( y / ( abs ` y ) ) ) x. (
    g ` X ) ) ) / ( 1 - ( ( ( 2 x. ( sqrt ` ( abs ` y ) ) ) / ( 1 + ( abs ` y
    ) ) ) x. ( ( * ` ( y / ( abs ` y ) ) ) x. ( g ` X ) ) ) ) ) ) ) $.
  $( Two-point extremal reduction for the open disk. A nonzero test value, a
    closed range of moduli, and the lift equation at the second point X
    suffice once positive candidates are injective and hit zero. $)
  rmex2cl $p |- ( ph -> E. f e. C ( f : A -1-1-onto-> B /\ 0 < ( M ` f ) ) )
    $=
    wph vy cA cB cC vf vg cH cM wph vz cB cC vg vh cM cX rmex2cl.def
      rmex2cl.read rmex2cl.all rmexbnd rmex2cl.cl rmex2cl.mem wph vz cB cC vg
      vh cH cM cX rmex2cl.def rmex2cl.read rmex2cl.mem rmex2cl.nonzero
      rmex2cl.all rmexpos rmex2cl.inj wph vf cv cC wcel wa cc0 vf cv cM cfv
      clt wbr wa vy cv cB vf cv crn cdif wcel wa vz cB cC vg vh vf cv cM cX vy
      cv rmex2cl.def rmex2cl.read wph vf cv cC wcel wa cc0 vf cv cM cfv clt
      wbr wa vf cv cC wcel vy cv cB vf cv crn cdif wcel wph vf cv cC wcel cc0
      vf cv cM cfv clt wbr simplr adantr wph vf cv cC wcel wa cc0 vf cv cM cfv
      clt wbr vy cv cB vf cv crn cdif wcel simplr wph vf cv cC wcel wa cc0 vf
      cv cM cfv clt wbr wa cc0 vf cv crn wcel vy cv cB vf cv crn cdif wcel
      rmex2cl.zero adantr wph vf cv cC wcel wa cc0 vf cv cM cfv clt wbr wa vy
      cv cB vf cv crn cdif wcel simpr wph vf cv cC wcel wa cc0 vf cv cM cfv
      clt wbr wa cX vg cv cfv cB wcel vg cC wral vy cv cB vf cv crn cdif wcel
      wph cX vg cv cfv cB wcel vg cC wral vf cv cC wcel cc0 vf cv cM cfv clt
      wbr rmex2cl.all ad2antrr adantr rmex2cl.lift rmexstep rmexcl $.
$}

${
  $d f ph $.
  $d f C $.
  $d f M $.
  $d f g $.
  $d f h $.
  $d g ph $.
  $d g B $.
  $d g C $.
  $d g H $.
  $d g M $.
  $d g X $.
  $d g h $.
  $d g z $.
  $d h C $.
  $d h H $.
  $d h X $.
  $d z H $.
  $d z X $.
  $d z y $.
  $d y ph $.
  $d y B $.
  $d y f $.
  $d y C $.
  $d y M $.
  $d y g $.
  $d J f $.
  $d J g $.
  rmex2cmp.def $e |- B = { z e. CC | ( abs ` z ) < 1 } $.
  rmex2cmp.read $e |- M = ( h e. C |-> ( abs ` ( h ` X ) ) ) $.
  rmex2cmp.set $e |- C = U. J $.
  rmex2cmp.cmp $e |- ( ph -> J e. Comp ) $.
  rmex2cmp.cn $e |- ( ph -> M e. ( J Cn ( topGen ` ran (,) ) ) ) $.
  rmex2cmp.mem $e |- ( ph -> H e. C ) $.
  rmex2cmp.nonzero $e |- ( ph -> ( H ` X ) =/= 0 ) $.
  rmex2cmp.all $e |- ( ph -> A. g e. C ( g ` X ) e. B ) $.
  rmex2cmp.inj $e |- ( ( ( ph /\ f e. C ) /\ 0 < ( M ` f ) ) -> f : A -1-1-> B
    ) $.
  rmex2cmp.zero $e |- ( ( ( ph /\ f e. C ) /\ 0 < ( M ` f ) ) -> 0 e. ran f )
    $.
  rmex2cmp.lift $e |- ( ( ( ( ph /\ f e. C ) /\ 0 < ( M ` f ) ) /\ y e. ( B \
    ran f ) ) -> E. g e. C ( f ` X ) = ( ( g ` X ) x. ( ( ( ( 2 x. ( sqrt ` (
    abs ` y ) ) ) / ( 1 + ( abs ` y ) ) ) - ( ( * ` ( y / ( abs ` y ) ) ) x. (
    g ` X ) ) ) / ( 1 - ( ( ( 2 x. ( sqrt ` ( abs ` y ) ) ) / ( 1 + ( abs ` y
    ) ) ) x. ( ( * ` ( y / ( abs ` y ) ) ) x. ( g ` X ) ) ) ) ) ) ) $.
  $( Compact-family version of the two-point extremal reduction. Compactness
    and continuity replace the closed scalar range hypothesis. $)
  rmex2cmp $p |- ( ph -> E. f e. C ( f : A -1-1-onto-> B /\ 0 < ( M ` f ) ) )
    $=
    wph vy cA cB cC vf vg cH cJ cM rmex2cmp.set rmex2cmp.cmp rmex2cmp.cn
      rmex2cmp.mem wph vz cB cC vg vh cH cM cX rmex2cmp.def rmex2cmp.read
      rmex2cmp.mem rmex2cmp.nonzero rmex2cmp.all rmexpos rmex2cmp.inj wph vf
      cv cC wcel wa cc0 vf cv cM cfv clt wbr wa vy cv cB vf cv crn cdif wcel
      wa vz cB cC vg vh vf cv cM cX vy cv rmex2cmp.def rmex2cmp.read wph vf cv
      cC wcel wa cc0 vf cv cM cfv clt wbr wa vf cv cC wcel vy cv cB vf cv crn
      cdif wcel wph vf cv cC wcel cc0 vf cv cM cfv clt wbr simplr adantr wph
      vf cv cC wcel wa cc0 vf cv cM cfv clt wbr vy cv cB vf cv crn cdif wcel
      simplr wph vf cv cC wcel wa cc0 vf cv cM cfv clt wbr wa cc0 vf cv crn
      wcel vy cv cB vf cv crn cdif wcel rmex2cmp.zero adantr wph vf cv cC wcel
      wa cc0 vf cv cM cfv clt wbr wa vy cv cB vf cv crn cdif wcel simpr wph vf
      cv cC wcel wa cc0 vf cv cM cfv clt wbr wa cX vg cv cfv cB wcel vg cC
      wral vy cv cB vf cv crn cdif wcel wph cX vg cv cfv cB wcel vg cC wral vf
      cv cC wcel cc0 vf cv cM cfv clt wbr rmex2cmp.all ad2antrr adantr
      rmex2cmp.lift rmexstep rmexcmp $.
$}

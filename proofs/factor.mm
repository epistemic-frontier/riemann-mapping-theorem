${
  rmrot.cn $e |- ( ph -> Y e. CC ) $.
  rmrot.ne $e |- ( ph -> Y =/= 0 ) $.
  $( Recover the omitted point from its radius and conjugated phase. This
    identifies the actual forbidden value for the square root. $)
  rmrotmiss $p |- ( ph -> ( ( abs ` Y ) / ( * ` ( Y / ( abs ` Y ) ) ) ) = Y )
    $=
    wph cY cabs cfv cY cY cabs cfv cdiv co ccj cfv cdiv co cY wceq cY cY cabs
      cfv cdiv co ccj cfv cY cmul co cY cabs cfv wceq wph cY cY cabs cfv cdiv
      co ccj cfv cY cY cabs cfv cdiv co ccj cfv ccj cfv cY cabs cfv cmul co
      cmul co cY cY cabs cfv cdiv co ccj cfv cY cmul co cY cabs cfv wph cY cY
      cabs cfv cdiv co ccj cfv ccj cfv cY cabs cfv cmul co cY cY cY cabs cfv
      cdiv co ccj cfv cmul wph cY cY cabs cfv cdiv co ccj cfv ccj cfv cY cabs
      cfv cmul co cY cY cabs cfv cdiv co cY cabs cfv cmul co cY wph cY cY cabs
      cfv cdiv co ccj cfv ccj cfv cY cY cabs cfv cdiv co cY cabs cfv cmul wph
      cY cY cabs cfv cdiv co wph cY cY cabs cfv rmrot.cn wph cY cabs cfv wph
      cY rmrot.cn abscld recnd wph cY rmrot.cn rmrot.ne absne0d divcld cjcjd
      oveq1d wph cY cY cabs cfv rmrot.cn wph cY cabs cfv wph cY rmrot.cn
      abscld recnd wph cY rmrot.cn rmrot.ne absne0d divcan1d eqtrd oveq2d wph
      cY cY cabs cfv cdiv co ccj cfv cY cabs cfv wph cY rmrot.cn rmrot.ne
      rmexargcl wph cY rmrot.cn rmrot.ne rmexarg wph cY cabs cfv wph cY
      rmrot.cn abscld recnd rmmbunrot eqtr3d wph cY cabs cfv cY cY cabs cfv
      cdiv co ccj cfv cY wph cY cabs cfv wph cY rmrot.cn abscld recnd wph cY
      rmrot.cn rmrot.ne rmexargcl rmrot.cn wph cY cY cabs cfv cdiv co ccj cfv
      wph cY rmrot.cn rmrot.ne rmexargcl wph cY rmrot.cn rmrot.ne rmexarg
      rmmbunit divmuld mpbird $.
$}

${
  rmmiss.0 $e |- ( ph -> 0 e. ran F ) $.
  rmmiss.om $e |- ( ph -> Y e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ ran F ) )
    $.
  rmmissnz $p |- ( ph -> Y =/= 0 ) $=
    wph cc0 cY wph cc0 cF crn wcel cc0 cY wne rmmiss.0 wph cY cF crn wcel wn
      cc0 cF crn wcel cc0 cY wne wi wph cY cc0 c1 cabs cmin ccom cbl cfv co
      wcel cY cF crn wcel wn wph cY cc0 c1 cabs cmin ccom cbl cfv co cF crn
      cdif wcel cY cc0 c1 cabs cmin ccom cbl cfv co wcel cY cF crn wcel wn wa
      rmmiss.om cY cc0 c1 cabs cmin ccom cbl cfv co cF crn eldif sylib simprd
      cY cF crn cc0 nelelne syl mpd necomd $.
  rmmisscn $p |- ( ph -> Y e. CC ) $=
    wph cY cc wcel cY cabs cfv c1 clt wbr wph cY cc0 c1 cabs cmin ccom cbl cfv
      co wcel cY cc wcel cY cabs cfv c1 clt wbr wa wph cY cc0 c1 cabs cmin
      ccom cbl cfv co wcel cY cF crn wcel wn wph cY cc0 c1 cabs cmin ccom cbl
      cfv co cF crn cdif wcel cY cc0 c1 cabs cmin ccom cbl cfv co wcel cY cF
      crn wcel wn wa rmmiss.om cY cc0 c1 cabs cmin ccom cbl cfv co cF crn
      eldif sylib simpld cY rmdkbel sylib simpld $.
  rmmisslt $p |- ( ph -> ( abs ` Y ) < 1 ) $=
    wph cY cc wcel cY cabs cfv c1 clt wbr wph cY cc0 c1 cabs cmin ccom cbl cfv
      co wcel cY cc wcel cY cabs cfv c1 clt wbr wa wph cY cc0 c1 cabs cmin
      ccom cbl cfv co wcel cY cF crn wcel wn wph cY cc0 c1 cabs cmin ccom cbl
      cfv co cF crn cdif wcel cY cc0 c1 cabs cmin ccom cbl cfv co wcel cY cF
      crn wcel wn wa rmmiss.om cY cc0 c1 cabs cmin ccom cbl cfv co cF crn
      eldif sylib simpld cY rmdkbel sylib simprd $.
  rmmissrad $p |- ( ph -> -. ( ( abs ` Y ) / ( * ` ( Y / ( abs ` Y ) ) ) ) e.
    ran F ) $=
    wph cY cabs cfv cY cY cabs cfv cdiv co ccj cfv cdiv co cF crn wcel cY cF
      crn wcel wph cY cc0 c1 cabs cmin ccom cbl cfv co wcel cY cF crn wcel wn
      wph cY cc0 c1 cabs cmin ccom cbl cfv co cF crn cdif wcel cY cc0 c1 cabs
      cmin ccom cbl cfv co wcel cY cF crn wcel wn wa rmmiss.om cY cc0 c1 cabs
      cmin ccom cbl cfv co cF crn eldif sylib simprd wph cY cabs cfv cY cY
      cabs cfv cdiv co ccj cfv cdiv co cY cF crn wph cY wph cF cY rmmiss.0
      rmmiss.om rmmisscn wph cF cY rmmiss.0 rmmiss.om rmmissnz rmrotmiss
      eleq1d mtbird $.
$}

${
  $d g F $.
  $d g X $.
  $d g Y $.
  $d g Q $.
  $( Substitution at the second marked point. $)
  rmvalueeq $p |- ( g = Q -> ( ( F ` X ) = ( ( g ` X ) x. ( ( ( ( 2 x. ( sqrt
    ` ( abs ` Y ) ) ) / ( 1 + ( abs ` Y ) ) ) - ( ( * ` ( Y / ( abs ` Y ) ) )
    x. ( g ` X ) ) ) / ( 1 - ( ( ( 2 x. ( sqrt ` ( abs ` Y ) ) ) / ( 1 + ( abs
    ` Y ) ) ) x. ( ( * ` ( Y / ( abs ` Y ) ) ) x. ( g ` X ) ) ) ) ) ) <-> ( F
    ` X ) = ( ( Q ` X ) x. ( ( ( ( 2 x. ( sqrt ` ( abs ` Y ) ) ) / ( 1 + ( abs
    ` Y ) ) ) - ( ( * ` ( Y / ( abs ` Y ) ) ) x. ( Q ` X ) ) ) / ( 1 - ( ( ( 2
    x. ( sqrt ` ( abs ` Y ) ) ) / ( 1 + ( abs ` Y ) ) ) x. ( ( * ` ( Y / ( abs
    ` Y ) ) ) x. ( Q ` X ) ) ) ) ) ) ) ) $=
    vg cv cQ wceq cX vg cv cfv c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv
      caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv cX vg cv cfv cmul co
      cmin co c1 c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv
      co cY cY cabs cfv cdiv co ccj cfv cX vg cv cfv cmul co cmul co cmin co
      cdiv co cmul co cX cQ cfv c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs
      cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv cX cQ cfv cmul co
      cmin co c1 c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv
      co cY cY cabs cfv cdiv co ccj cfv cX cQ cfv cmul co cmul co cmin co cdiv
      co cmul co cX cF cfv vg cv cQ wceq cX vg cv cfv cX cQ cfv c2 cY cabs cfv
      csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co
      ccj cfv cX vg cv cfv cmul co cmin co c1 c2 cY cabs cfv csqrt cfv cmul co
      c1 cY cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv cX vg cv
      cfv cmul co cmul co cmin co cdiv co c2 cY cabs cfv csqrt cfv cmul co c1
      cY cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv cX cQ cfv
      cmul co cmin co c1 c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc
      co cdiv co cY cY cabs cfv cdiv co ccj cfv cX cQ cfv cmul co cmul co cmin
      co cdiv co cmul vg cv cQ wceq cX vg cv cQ vg cv cQ wceq id fveq1d vg cv
      cQ wceq c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co
      cY cY cabs cfv cdiv co ccj cfv cX vg cv cfv cmul co cmin co c2 cY cabs
      cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs cfv
      cdiv co ccj cfv cX cQ cfv cmul co cmin co c1 c2 cY cabs cfv csqrt cfv
      cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv
      cX vg cv cfv cmul co cmul co cmin co c1 c2 cY cabs cfv csqrt cfv cmul co
      c1 cY cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv cX cQ cfv
      cmul co cmul co cmin co cdiv vg cv cQ wceq cY cY cabs cfv cdiv co ccj
      cfv cX vg cv cfv cmul co cY cY cabs cfv cdiv co ccj cfv cX cQ cfv cmul
      co c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cmin
      vg cv cQ wceq cX vg cv cfv cX cQ cfv cY cY cabs cfv cdiv co ccj cfv cmul
      vg cv cQ wceq cX vg cv cQ vg cv cQ wceq id fveq1d oveq2d oveq2d vg cv cQ
      wceq c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cY
      cY cabs cfv cdiv co ccj cfv cX vg cv cfv cmul co cmul co c2 cY cabs cfv
      csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co
      ccj cfv cX cQ cfv cmul co cmul co c1 cmin vg cv cQ wceq cY cY cabs cfv
      cdiv co ccj cfv cX vg cv cfv cmul co cY cY cabs cfv cdiv co ccj cfv cX
      cQ cfv cmul co c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co
      cdiv co cmul vg cv cQ wceq cX vg cv cfv cX cQ cfv cY cY cabs cfv cdiv co
      ccj cfv cmul vg cv cQ wceq cX vg cv cQ vg cv cQ wceq id fveq1d oveq2d
      oveq2d oveq2d oveq12d oveq12d eqeq2d $.
$}

${
  $d l A $.
  $d l F $.
  $d l t $.
  $d l q $.
  $d l g $.
  $d l Y $.
  $d d A $.
  $d d F $.
  $d d t $.
  $d d q $.
  $d d g $.
  $d d Y $.
  $d l d $.
  $d t A $.
  $d t F $.
  $d t X $.
  $d t Y $.
  $d t ph $.
  $d t C $.
  $d q A $.
  $d q F $.
  $d q X $.
  $d q Y $.
  $d q ph $.
  $d q C $.
  $d g A $.
  $d g F $.
  $d g X $.
  $d g Y $.
  $d g ph $.
  $d g C $.
  $d t q g $.
  rmstep.def $e |- C = { d e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m A ) | ( ( d
    ` 0 ) = 0 /\ A C_ dom ( CC _D d ) /\ E. l e. ( ( 0 ( ball ` ( abs o. - ) )
    1 ) ^m ( 0 ( ball ` ( abs o. - ) ) 1 ) ) ( ( 0 ( ball ` ( abs o. - ) ) 1 )
    C_ dom ( CC _D l ) /\ ( l o. d ) = ( _I |` A ) ) ) } $.
  rmstep.oa $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmstep.z $e |- ( ph -> 0 e. A ) $.
  rmstep.x $e |- ( ph -> X e. A ) $.
  rmstep.f $e |- ( ph -> F e. C ) $.
  rmstep.om $e |- ( ph -> Y e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ ran F ) )
    $.
  rmstep.factor $e |- ( ph -> E. q e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m A )
    ( ( q ` 0 ) = 0 /\ A C_ dom ( CC _D q ) /\ ( ( t e. ( 0 ( ball ` ( abs o.
    - ) ) 1 ) |-> ( t x. ( ( ( ( 2 x. ( sqrt ` ( abs ` Y ) ) ) / ( 1 + ( abs `
    Y ) ) ) - ( ( * ` ( Y / ( abs ` Y ) ) ) x. t ) ) / ( 1 - ( ( ( 2 x. ( sqrt
    ` ( abs ` Y ) ) ) / ( 1 + ( abs ` Y ) ) ) x. ( ( * ` ( Y / ( abs ` Y ) ) )
    x. t ) ) ) ) ) ) o. q ) = F ) ) $.
  $( Lift the forward map at an omission, transport the left inverse, and
    evaluate the exact factorization at X. No strict improvement is assumed.
    $)
  rmstep $p |- ( ph -> E. g e. C ( F ` X ) = ( ( g ` X ) x. ( ( ( ( 2 x. (
    sqrt ` ( abs ` Y ) ) ) / ( 1 + ( abs ` Y ) ) ) - ( ( * ` ( Y / ( abs ` Y )
    ) ) x. ( g ` X ) ) ) / ( 1 - ( ( ( 2 x. ( sqrt ` ( abs ` Y ) ) ) / ( 1 + (
    abs ` Y ) ) ) x. ( ( * ` ( Y / ( abs ` Y ) ) ) x. ( g ` X ) ) ) ) ) ) ) $=
    wph cc0 vq cv cfv cc0 wceq cA cc vq cv cdv co cdm wss vt cc0 c1 cabs cmin
      ccom cbl cfv co vt cv c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv
      caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv vt cv cmul co cmin co c1
      c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cY cY
      cabs cfv cdiv co ccj cfv vt cv cmul co cmul co cmin co cdiv co cmul co
      cmpt vq cv ccom cF wceq w3a cX cF cfv cX vg cv cfv c2 cY cabs cfv csqrt
      cfv cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj
      cfv cX vg cv cfv cmul co cmin co c1 c2 cY cabs cfv csqrt cfv cmul co c1
      cY cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv cX vg cv cfv
      cmul co cmul co cmin co cdiv co cmul co wceq vg cC wrex vq cc0 c1 cabs
      cmin ccom cbl cfv co cA cmap co rmstep.factor wph vq cv cc0 c1 cabs cmin
      ccom cbl cfv co cA cmap co wcel cc0 vq cv cfv cc0 wceq cA cc vq cv cdv
      co cdm wss vt cc0 c1 cabs cmin ccom cbl cfv co vt cv c2 cY cabs cfv
      csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co
      ccj cfv vt cv cmul co cmin co c1 c2 cY cabs cfv csqrt cfv cmul co c1 cY
      cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv vt cv cmul co
      cmul co cmin co cdiv co cmul co cmpt vq cv ccom cF wceq w3a wa wa cX cF
      cfv cX vg cv cfv c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc
      co cdiv co cY cY cabs cfv cdiv co ccj cfv cX vg cv cfv cmul co cmin co
      c1 c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cY
      cY cabs cfv cdiv co ccj cfv cX vg cv cfv cmul co cmul co cmin co cdiv co
      cmul co wceq cX cF cfv cX vq cv cfv c2 cY cabs cfv csqrt cfv cmul co c1
      cY cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv cX vq cv cfv
      cmul co cmin co c1 c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc
      co cdiv co cY cY cabs cfv cdiv co ccj cfv cX vq cv cfv cmul co cmul co
      cmin co cdiv co cmul co wceq vg vq cv cC vq cv vg cF cX cY rmvalueeq wph
      vq cv cc0 c1 cabs cmin ccom cbl cfv co cA cmap co wcel cc0 vq cv cfv cc0
      wceq cA cc vq cv cdv co cdm wss vt cc0 c1 cabs cmin ccom cbl cfv co vt
      cv c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cY
      cY cabs cfv cdiv co ccj cfv vt cv cmul co cmin co c1 c2 cY cabs cfv
      csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co
      ccj cfv vt cv cmul co cmul co cmin co cdiv co cmul co cmpt vq cv ccom cF
      wceq w3a wa wa cA cc0 c1 cabs cmin ccom cbl cfv co cC vq cv vt cc0 c1
      cabs cmin ccom cbl cfv co vt cv c2 cY cabs cfv csqrt cfv cmul co c1 cY
      cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv vt cv cmul co
      cmin co c1 c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv
      co cY cY cabs cfv cdiv co ccj cfv vt cv cmul co cmul co cmin co cdiv co
      cmul co cmpt cF vd vl rmstep.def wph cA ccnfld ctopn cfv wcel vq cv cc0
      c1 cabs cmin ccom cbl cfv co cA cmap co wcel cc0 vq cv cfv cc0 wceq cA
      cc vq cv cdv co cdm wss vt cc0 c1 cabs cmin ccom cbl cfv co vt cv c2 cY
      cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs
      cfv cdiv co ccj cfv vt cv cmul co cmin co c1 c2 cY cabs cfv csqrt cfv
      cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv
      vt cv cmul co cmul co cmin co cdiv co cmul co cmpt vq cv ccom cF wceq
      w3a wa rmstep.oa adantr cc0 c1 cabs cmin ccom cbl cfv co ccnfld ctopn
      cfv wcel wph vq cv cc0 c1 cabs cmin ccom cbl cfv co cA cmap co wcel cc0
      vq cv cfv cc0 wceq cA cc vq cv cdv co cdm wss vt cc0 c1 cabs cmin ccom
      cbl cfv co vt cv c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc
      co cdiv co cY cY cabs cfv cdiv co ccj cfv vt cv cmul co cmin co c1 c2 cY
      cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs
      cfv cdiv co ccj cfv vt cv cmul co cmul co cmin co cdiv co cmul co cmpt
      vq cv ccom cF wceq w3a wa wa rmdkbop a1i wph cF cC wcel vq cv cc0 c1
      cabs cmin ccom cbl cfv co cA cmap co wcel cc0 vq cv cfv cc0 wceq cA cc
      vq cv cdv co cdm wss vt cc0 c1 cabs cmin ccom cbl cfv co vt cv c2 cY
      cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs
      cfv cdiv co ccj cfv vt cv cmul co cmin co c1 c2 cY cabs cfv csqrt cfv
      cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv
      vt cv cmul co cmul co cmin co cdiv co cmul co cmpt vq cv ccom cF wceq
      w3a wa rmstep.f adantr wph cc0 c1 cabs cmin ccom cbl cfv co cc0 c1 cabs
      cmin ccom cbl cfv co vt cc0 c1 cabs cmin ccom cbl cfv co vt cv c2 cY
      cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs
      cfv cdiv co ccj cfv vt cv cmul co cmin co c1 c2 cY cabs cfv csqrt cfv
      cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv
      vt cv cmul co cmul co cmin co cdiv co cmul co cmpt wf vq cv cc0 c1 cabs
      cmin ccom cbl cfv co cA cmap co wcel cc0 vq cv cfv cc0 wceq cA cc vq cv
      cdv co cdm wss vt cc0 c1 cabs cmin ccom cbl cfv co vt cv c2 cY cabs cfv
      csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co
      ccj cfv vt cv cmul co cmin co c1 c2 cY cabs cfv csqrt cfv cmul co c1 cY
      cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv vt cv cmul co
      cmul co cmin co cdiv co cmul co cmpt vq cv ccom cF wceq w3a wa wph vt cY
      cY cabs cfv cdiv co ccj cfv c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs
      cfv caddc co cdiv co wph cY cabs cfv wph cY wph cF cY wph cA cc0 c1 cabs
      cmin ccom cbl cfv co cC cF vd vl rmstep.def rmstep.oa cc0 c1 cabs cmin
      ccom cbl cfv co ccnfld ctopn cfv wcel wph rmdkbop a1i rmstep.f rmstep.z
      rmpairz rmstep.om rmmisscn abscld wph cY cabs cfv wph cY wph cF cY wph
      cA cc0 c1 cabs cmin ccom cbl cfv co cC cF vd vl rmstep.def rmstep.oa cc0
      c1 cabs cmin ccom cbl cfv co ccnfld ctopn cfv wcel wph rmdkbop a1i
      rmstep.f rmstep.z rmpairz rmstep.om rmmisscn wph cF cY wph cA cc0 c1
      cabs cmin ccom cbl cfv co cC cF vd vl rmstep.def rmstep.oa cc0 c1 cabs
      cmin ccom cbl cfv co ccnfld ctopn cfv wcel wph rmdkbop a1i rmstep.f
      rmstep.z rmpairz rmstep.om rmmissnz absrpcld rpgt0d wph cF cY wph cA cc0
      c1 cabs cmin ccom cbl cfv co cC cF vd vl rmstep.def rmstep.oa cc0 c1
      cabs cmin ccom cbl cfv co ccnfld ctopn cfv wcel wph rmdkbop a1i rmstep.f
      rmstep.z rmpairz rmstep.om rmmisslt rmrtre wph cc0 c2 cY cabs cfv csqrt
      cfv cmul co c1 cY cabs cfv caddc co cdiv co cc0 cr wcel wph 0re a1i wph
      cY cabs cfv wph cY wph cF cY wph cA cc0 c1 cabs cmin ccom cbl cfv co cC
      cF vd vl rmstep.def rmstep.oa cc0 c1 cabs cmin ccom cbl cfv co ccnfld
      ctopn cfv wcel wph rmdkbop a1i rmstep.f rmstep.z rmpairz rmstep.om
      rmmisscn abscld wph cY cabs cfv wph cY wph cF cY wph cA cc0 c1 cabs cmin
      ccom cbl cfv co cC cF vd vl rmstep.def rmstep.oa cc0 c1 cabs cmin ccom
      cbl cfv co ccnfld ctopn cfv wcel wph rmdkbop a1i rmstep.f rmstep.z
      rmpairz rmstep.om rmmisscn wph cF cY wph cA cc0 c1 cabs cmin ccom cbl
      cfv co cC cF vd vl rmstep.def rmstep.oa cc0 c1 cabs cmin ccom cbl cfv co
      ccnfld ctopn cfv wcel wph rmdkbop a1i rmstep.f rmstep.z rmpairz
      rmstep.om rmmissnz absrpcld rpgt0d wph cF cY wph cA cc0 c1 cabs cmin
      ccom cbl cfv co cC cF vd vl rmstep.def rmstep.oa cc0 c1 cabs cmin ccom
      cbl cfv co ccnfld ctopn cfv wcel wph rmdkbop a1i rmstep.f rmstep.z
      rmpairz rmstep.om rmmisslt rmrtre wph cY cabs cfv wph cY wph cF cY wph
      cA cc0 c1 cabs cmin ccom cbl cfv co cC cF vd vl rmstep.def rmstep.oa cc0
      c1 cabs cmin ccom cbl cfv co ccnfld ctopn cfv wcel wph rmdkbop a1i
      rmstep.f rmstep.z rmpairz rmstep.om rmmisscn abscld wph cY cabs cfv wph
      cY wph cF cY wph cA cc0 c1 cabs cmin ccom cbl cfv co cC cF vd vl
      rmstep.def rmstep.oa cc0 c1 cabs cmin ccom cbl cfv co ccnfld ctopn cfv
      wcel wph rmdkbop a1i rmstep.f rmstep.z rmpairz rmstep.om rmmisscn wph cF
      cY wph cA cc0 c1 cabs cmin ccom cbl cfv co cC cF vd vl rmstep.def
      rmstep.oa cc0 c1 cabs cmin ccom cbl cfv co ccnfld ctopn cfv wcel wph
      rmdkbop a1i rmstep.f rmstep.z rmpairz rmstep.om rmmissnz absrpcld rpgt0d
      wph cF cY wph cA cc0 c1 cabs cmin ccom cbl cfv co cC cF vd vl rmstep.def
      rmstep.oa cc0 c1 cabs cmin ccom cbl cfv co ccnfld ctopn cfv wcel wph
      rmdkbop a1i rmstep.f rmstep.z rmpairz rmstep.om rmmisslt rmrtpos ltled
      wph cY cabs cfv wph cY wph cF cY wph cA cc0 c1 cabs cmin ccom cbl cfv co
      cC cF vd vl rmstep.def rmstep.oa cc0 c1 cabs cmin ccom cbl cfv co ccnfld
      ctopn cfv wcel wph rmdkbop a1i rmstep.f rmstep.z rmpairz rmstep.om
      rmmisscn abscld wph cY cabs cfv wph cY wph cF cY wph cA cc0 c1 cabs cmin
      ccom cbl cfv co cC cF vd vl rmstep.def rmstep.oa cc0 c1 cabs cmin ccom
      cbl cfv co ccnfld ctopn cfv wcel wph rmdkbop a1i rmstep.f rmstep.z
      rmpairz rmstep.om rmmisscn wph cF cY wph cA cc0 c1 cabs cmin ccom cbl
      cfv co cC cF vd vl rmstep.def rmstep.oa cc0 c1 cabs cmin ccom cbl cfv co
      ccnfld ctopn cfv wcel wph rmdkbop a1i rmstep.f rmstep.z rmpairz
      rmstep.om rmmissnz absrpcld rpgt0d wph cF cY wph cA cc0 c1 cabs cmin
      ccom cbl cfv co cC cF vd vl rmstep.def rmstep.oa cc0 c1 cabs cmin ccom
      cbl cfv co ccnfld ctopn cfv wcel wph rmdkbop a1i rmstep.f rmstep.z
      rmpairz rmstep.om rmmisslt rmrate wph cY wph cF cY wph cA cc0 c1 cabs
      cmin ccom cbl cfv co cC cF vd vl rmstep.def rmstep.oa cc0 c1 cabs cmin
      ccom cbl cfv co ccnfld ctopn cfv wcel wph rmdkbop a1i rmstep.f rmstep.z
      rmpairz rmstep.om rmmisscn wph cF cY wph cA cc0 c1 cabs cmin ccom cbl
      cfv co cC cF vd vl rmstep.def rmstep.oa cc0 c1 cabs cmin ccom cbl cfv co
      ccnfld ctopn cfv wcel wph rmdkbop a1i rmstep.f rmstep.z rmpairz
      rmstep.om rmmissnz rmexargcl wph cY wph cF cY wph cA cc0 c1 cabs cmin
      ccom cbl cfv co cC cF vd vl rmstep.def rmstep.oa cc0 c1 cabs cmin ccom
      cbl cfv co ccnfld ctopn cfv wcel wph rmdkbop a1i rmstep.f rmstep.z
      rmpairz rmstep.om rmmisscn wph cF cY wph cA cc0 c1 cabs cmin ccom cbl
      cfv co cC cF vd vl rmstep.def rmstep.oa cc0 c1 cabs cmin ccom cbl cfv co
      ccnfld ctopn cfv wcel wph rmdkbop a1i rmstep.f rmstep.z rmpairz
      rmstep.om rmmissnz rmexarg rmblf adantr wph cc0 c1 cabs cmin ccom cbl
      cfv co cc vt cc0 c1 cabs cmin ccom cbl cfv co vt cv c2 cY cabs cfv csqrt
      cfv cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj
      cfv vt cv cmul co cmin co c1 c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs
      cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv vt cv cmul co cmul
      co cmin co cdiv co cmul co cmpt cdv co cdm wss vq cv cc0 c1 cabs cmin
      ccom cbl cfv co cA cmap co wcel cc0 vq cv cfv cc0 wceq cA cc vq cv cdv
      co cdm wss vt cc0 c1 cabs cmin ccom cbl cfv co vt cv c2 cY cabs cfv
      csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co
      ccj cfv vt cv cmul co cmin co c1 c2 cY cabs cfv csqrt cfv cmul co c1 cY
      cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv vt cv cmul co
      cmul co cmin co cdiv co cmul co cmpt vq cv ccom cF wceq w3a wa wph vt cY
      cY cabs cfv cdiv co ccj cfv c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs
      cfv caddc co cdiv co wph cY cabs cfv wph cY wph cF cY wph cA cc0 c1 cabs
      cmin ccom cbl cfv co cC cF vd vl rmstep.def rmstep.oa cc0 c1 cabs cmin
      ccom cbl cfv co ccnfld ctopn cfv wcel wph rmdkbop a1i rmstep.f rmstep.z
      rmpairz rmstep.om rmmisscn abscld wph cY cabs cfv wph cY wph cF cY wph
      cA cc0 c1 cabs cmin ccom cbl cfv co cC cF vd vl rmstep.def rmstep.oa cc0
      c1 cabs cmin ccom cbl cfv co ccnfld ctopn cfv wcel wph rmdkbop a1i
      rmstep.f rmstep.z rmpairz rmstep.om rmmisscn wph cF cY wph cA cc0 c1
      cabs cmin ccom cbl cfv co cC cF vd vl rmstep.def rmstep.oa cc0 c1 cabs
      cmin ccom cbl cfv co ccnfld ctopn cfv wcel wph rmdkbop a1i rmstep.f
      rmstep.z rmpairz rmstep.om rmmissnz absrpcld rpgt0d wph cF cY wph cA cc0
      c1 cabs cmin ccom cbl cfv co cC cF vd vl rmstep.def rmstep.oa cc0 c1
      cabs cmin ccom cbl cfv co ccnfld ctopn cfv wcel wph rmdkbop a1i rmstep.f
      rmstep.z rmpairz rmstep.om rmmisslt rmrtre wph cc0 c2 cY cabs cfv csqrt
      cfv cmul co c1 cY cabs cfv caddc co cdiv co cc0 cr wcel wph 0re a1i wph
      cY cabs cfv wph cY wph cF cY wph cA cc0 c1 cabs cmin ccom cbl cfv co cC
      cF vd vl rmstep.def rmstep.oa cc0 c1 cabs cmin ccom cbl cfv co ccnfld
      ctopn cfv wcel wph rmdkbop a1i rmstep.f rmstep.z rmpairz rmstep.om
      rmmisscn abscld wph cY cabs cfv wph cY wph cF cY wph cA cc0 c1 cabs cmin
      ccom cbl cfv co cC cF vd vl rmstep.def rmstep.oa cc0 c1 cabs cmin ccom
      cbl cfv co ccnfld ctopn cfv wcel wph rmdkbop a1i rmstep.f rmstep.z
      rmpairz rmstep.om rmmisscn wph cF cY wph cA cc0 c1 cabs cmin ccom cbl
      cfv co cC cF vd vl rmstep.def rmstep.oa cc0 c1 cabs cmin ccom cbl cfv co
      ccnfld ctopn cfv wcel wph rmdkbop a1i rmstep.f rmstep.z rmpairz
      rmstep.om rmmissnz absrpcld rpgt0d wph cF cY wph cA cc0 c1 cabs cmin
      ccom cbl cfv co cC cF vd vl rmstep.def rmstep.oa cc0 c1 cabs cmin ccom
      cbl cfv co ccnfld ctopn cfv wcel wph rmdkbop a1i rmstep.f rmstep.z
      rmpairz rmstep.om rmmisslt rmrtre wph cY cabs cfv wph cY wph cF cY wph
      cA cc0 c1 cabs cmin ccom cbl cfv co cC cF vd vl rmstep.def rmstep.oa cc0
      c1 cabs cmin ccom cbl cfv co ccnfld ctopn cfv wcel wph rmdkbop a1i
      rmstep.f rmstep.z rmpairz rmstep.om rmmisscn abscld wph cY cabs cfv wph
      cY wph cF cY wph cA cc0 c1 cabs cmin ccom cbl cfv co cC cF vd vl
      rmstep.def rmstep.oa cc0 c1 cabs cmin ccom cbl cfv co ccnfld ctopn cfv
      wcel wph rmdkbop a1i rmstep.f rmstep.z rmpairz rmstep.om rmmisscn wph cF
      cY wph cA cc0 c1 cabs cmin ccom cbl cfv co cC cF vd vl rmstep.def
      rmstep.oa cc0 c1 cabs cmin ccom cbl cfv co ccnfld ctopn cfv wcel wph
      rmdkbop a1i rmstep.f rmstep.z rmpairz rmstep.om rmmissnz absrpcld rpgt0d
      wph cF cY wph cA cc0 c1 cabs cmin ccom cbl cfv co cC cF vd vl rmstep.def
      rmstep.oa cc0 c1 cabs cmin ccom cbl cfv co ccnfld ctopn cfv wcel wph
      rmdkbop a1i rmstep.f rmstep.z rmpairz rmstep.om rmmisslt rmrtpos ltled
      wph cY cabs cfv wph cY wph cF cY wph cA cc0 c1 cabs cmin ccom cbl cfv co
      cC cF vd vl rmstep.def rmstep.oa cc0 c1 cabs cmin ccom cbl cfv co ccnfld
      ctopn cfv wcel wph rmdkbop a1i rmstep.f rmstep.z rmpairz rmstep.om
      rmmisscn abscld wph cY cabs cfv wph cY wph cF cY wph cA cc0 c1 cabs cmin
      ccom cbl cfv co cC cF vd vl rmstep.def rmstep.oa cc0 c1 cabs cmin ccom
      cbl cfv co ccnfld ctopn cfv wcel wph rmdkbop a1i rmstep.f rmstep.z
      rmpairz rmstep.om rmmisscn wph cF cY wph cA cc0 c1 cabs cmin ccom cbl
      cfv co cC cF vd vl rmstep.def rmstep.oa cc0 c1 cabs cmin ccom cbl cfv co
      ccnfld ctopn cfv wcel wph rmdkbop a1i rmstep.f rmstep.z rmpairz
      rmstep.om rmmissnz absrpcld rpgt0d wph cF cY wph cA cc0 c1 cabs cmin
      ccom cbl cfv co cC cF vd vl rmstep.def rmstep.oa cc0 c1 cabs cmin ccom
      cbl cfv co ccnfld ctopn cfv wcel wph rmdkbop a1i rmstep.f rmstep.z
      rmpairz rmstep.om rmmisslt rmrate wph cY wph cF cY wph cA cc0 c1 cabs
      cmin ccom cbl cfv co cC cF vd vl rmstep.def rmstep.oa cc0 c1 cabs cmin
      ccom cbl cfv co ccnfld ctopn cfv wcel wph rmdkbop a1i rmstep.f rmstep.z
      rmpairz rmstep.om rmmisscn wph cF cY wph cA cc0 c1 cabs cmin ccom cbl
      cfv co cC cF vd vl rmstep.def rmstep.oa cc0 c1 cabs cmin ccom cbl cfv co
      ccnfld ctopn cfv wcel wph rmdkbop a1i rmstep.f rmstep.z rmpairz
      rmstep.om rmmissnz rmexargcl wph cY wph cF cY wph cA cc0 c1 cabs cmin
      ccom cbl cfv co cC cF vd vl rmstep.def rmstep.oa cc0 c1 cabs cmin ccom
      cbl cfv co ccnfld ctopn cfv wcel wph rmdkbop a1i rmstep.f rmstep.z
      rmpairz rmstep.om rmmisscn wph cF cY wph cA cc0 c1 cabs cmin ccom cbl
      cfv co cC cF vd vl rmstep.def rmstep.oa cc0 c1 cabs cmin ccom cbl cfv co
      ccnfld ctopn cfv wcel wph rmdkbop a1i rmstep.f rmstep.z rmpairz
      rmstep.om rmmissnz rmexarg rmblhol adantr wph vq cv cc0 c1 cabs cmin
      ccom cbl cfv co cA cmap co wcel cc0 vq cv cfv cc0 wceq cA cc vq cv cdv
      co cdm wss vt cc0 c1 cabs cmin ccom cbl cfv co vt cv c2 cY cabs cfv
      csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co
      ccj cfv vt cv cmul co cmin co c1 c2 cY cabs cfv csqrt cfv cmul co c1 cY
      cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv vt cv cmul co
      cmul co cmin co cdiv co cmul co cmpt vq cv ccom cF wceq w3a wa wa cA cc0
      c1 cabs cmin ccom cbl cfv co vq cv wph vq cv cc0 c1 cabs cmin ccom cbl
      cfv co cA cmap co wcel cc0 vq cv cfv cc0 wceq cA cc vq cv cdv co cdm wss
      vt cc0 c1 cabs cmin ccom cbl cfv co vt cv c2 cY cabs cfv csqrt cfv cmul
      co c1 cY cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv vt cv
      cmul co cmin co c1 c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc
      co cdiv co cY cY cabs cfv cdiv co ccj cfv vt cv cmul co cmul co cmin co
      cdiv co cmul co cmpt vq cv ccom cF wceq w3a simprl elmaprd wph vq cv cc0
      c1 cabs cmin ccom cbl cfv co cA cmap co wcel cc0 vq cv cfv cc0 wceq cA
      cc vq cv cdv co cdm wss vt cc0 c1 cabs cmin ccom cbl cfv co vt cv c2 cY
      cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs
      cfv cdiv co ccj cfv vt cv cmul co cmin co c1 c2 cY cabs cfv csqrt cfv
      cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv
      vt cv cmul co cmul co cmin co cdiv co cmul co cmpt vq cv ccom cF wceq
      w3a wa wa cc0 vq cv cfv cc0 wceq cA cc vq cv cdv co cdm wss vt cc0 c1
      cabs cmin ccom cbl cfv co vt cv c2 cY cabs cfv csqrt cfv cmul co c1 cY
      cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv vt cv cmul co
      cmin co c1 c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv
      co cY cY cabs cfv cdiv co ccj cfv vt cv cmul co cmul co cmin co cdiv co
      cmul co cmpt vq cv ccom cF wceq wph vq cv cc0 c1 cabs cmin ccom cbl cfv
      co cA cmap co wcel cc0 vq cv cfv cc0 wceq cA cc vq cv cdv co cdm wss vt
      cc0 c1 cabs cmin ccom cbl cfv co vt cv c2 cY cabs cfv csqrt cfv cmul co
      c1 cY cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv vt cv
      cmul co cmin co c1 c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc
      co cdiv co cY cY cabs cfv cdiv co ccj cfv vt cv cmul co cmul co cmin co
      cdiv co cmul co cmpt vq cv ccom cF wceq w3a simprr simp2d wph vq cv cc0
      c1 cabs cmin ccom cbl cfv co cA cmap co wcel cc0 vq cv cfv cc0 wceq cA
      cc vq cv cdv co cdm wss vt cc0 c1 cabs cmin ccom cbl cfv co vt cv c2 cY
      cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs
      cfv cdiv co ccj cfv vt cv cmul co cmin co c1 c2 cY cabs cfv csqrt cfv
      cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv
      vt cv cmul co cmul co cmin co cdiv co cmul co cmpt vq cv ccom cF wceq
      w3a wa wa cc0 vq cv cfv cc0 wceq cA cc vq cv cdv co cdm wss vt cc0 c1
      cabs cmin ccom cbl cfv co vt cv c2 cY cabs cfv csqrt cfv cmul co c1 cY
      cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv vt cv cmul co
      cmin co c1 c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv
      co cY cY cabs cfv cdiv co ccj cfv vt cv cmul co cmul co cmin co cdiv co
      cmul co cmpt vq cv ccom cF wceq wph vq cv cc0 c1 cabs cmin ccom cbl cfv
      co cA cmap co wcel cc0 vq cv cfv cc0 wceq cA cc vq cv cdv co cdm wss vt
      cc0 c1 cabs cmin ccom cbl cfv co vt cv c2 cY cabs cfv csqrt cfv cmul co
      c1 cY cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv vt cv
      cmul co cmin co c1 c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc
      co cdiv co cY cY cabs cfv cdiv co ccj cfv vt cv cmul co cmul co cmin co
      cdiv co cmul co cmpt vq cv ccom cF wceq w3a simprr simp1d wph vq cv cc0
      c1 cabs cmin ccom cbl cfv co cA cmap co wcel cc0 vq cv cfv cc0 wceq cA
      cc vq cv cdv co cdm wss vt cc0 c1 cabs cmin ccom cbl cfv co vt cv c2 cY
      cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs
      cfv cdiv co ccj cfv vt cv cmul co cmin co c1 c2 cY cabs cfv csqrt cfv
      cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv
      vt cv cmul co cmul co cmin co cdiv co cmul co cmpt vq cv ccom cF wceq
      w3a wa wa cc0 vq cv cfv cc0 wceq cA cc vq cv cdv co cdm wss vt cc0 c1
      cabs cmin ccom cbl cfv co vt cv c2 cY cabs cfv csqrt cfv cmul co c1 cY
      cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv vt cv cmul co
      cmin co c1 c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv
      co cY cY cabs cfv cdiv co ccj cfv vt cv cmul co cmul co cmin co cdiv co
      cmul co cmpt vq cv ccom cF wceq wph vq cv cc0 c1 cabs cmin ccom cbl cfv
      co cA cmap co wcel cc0 vq cv cfv cc0 wceq cA cc vq cv cdv co cdm wss vt
      cc0 c1 cabs cmin ccom cbl cfv co vt cv c2 cY cabs cfv csqrt cfv cmul co
      c1 cY cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv vt cv
      cmul co cmin co c1 c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc
      co cdiv co cY cY cabs cfv cdiv co ccj cfv vt cv cmul co cmul co cmin co
      cdiv co cmul co cmpt vq cv ccom cF wceq w3a simprr simp3d rmpairup wph
      vq cv cc0 c1 cabs cmin ccom cbl cfv co cA cmap co wcel cc0 vq cv cfv cc0
      wceq cA cc vq cv cdv co cdm wss vt cc0 c1 cabs cmin ccom cbl cfv co vt
      cv c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cY
      cY cabs cfv cdiv co ccj cfv vt cv cmul co cmin co c1 c2 cY cabs cfv
      csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co
      ccj cfv vt cv cmul co cmul co cmin co cdiv co cmul co cmpt vq cv ccom cF
      wceq w3a wa wa cX cF cfv cX vq cv cfv vt cc0 c1 cabs cmin ccom cbl cfv
      co vt cv c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv
      co cY cY cabs cfv cdiv co ccj cfv vt cv cmul co cmin co c1 c2 cY cabs
      cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs cfv
      cdiv co ccj cfv vt cv cmul co cmul co cmin co cdiv co cmul co cmpt cfv
      cX vq cv cfv c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co
      cdiv co cY cY cabs cfv cdiv co ccj cfv cX vq cv cfv cmul co cmin co c1
      c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cY cY
      cabs cfv cdiv co ccj cfv cX vq cv cfv cmul co cmul co cmin co cdiv co
      cmul co wph vq cv cc0 c1 cabs cmin ccom cbl cfv co cA cmap co wcel cc0
      vq cv cfv cc0 wceq cA cc vq cv cdv co cdm wss vt cc0 c1 cabs cmin ccom
      cbl cfv co vt cv c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc
      co cdiv co cY cY cabs cfv cdiv co ccj cfv vt cv cmul co cmin co c1 c2 cY
      cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs
      cfv cdiv co ccj cfv vt cv cmul co cmul co cmin co cdiv co cmul co cmpt
      vq cv ccom cF wceq w3a wa wa cX vt cc0 c1 cabs cmin ccom cbl cfv co vt
      cv c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cY
      cY cabs cfv cdiv co ccj cfv vt cv cmul co cmin co c1 c2 cY cabs cfv
      csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co
      ccj cfv vt cv cmul co cmul co cmin co cdiv co cmul co cmpt vq cv ccom
      cfv cX cF cfv cX vq cv cfv vt cc0 c1 cabs cmin ccom cbl cfv co vt cv c2
      cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs
      cfv cdiv co ccj cfv vt cv cmul co cmin co c1 c2 cY cabs cfv csqrt cfv
      cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv
      vt cv cmul co cmul co cmin co cdiv co cmul co cmpt cfv wph vq cv cc0 c1
      cabs cmin ccom cbl cfv co cA cmap co wcel cc0 vq cv cfv cc0 wceq cA cc
      vq cv cdv co cdm wss vt cc0 c1 cabs cmin ccom cbl cfv co vt cv c2 cY
      cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs
      cfv cdiv co ccj cfv vt cv cmul co cmin co c1 c2 cY cabs cfv csqrt cfv
      cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv
      vt cv cmul co cmul co cmin co cdiv co cmul co cmpt vq cv ccom cF wceq
      w3a wa wa cX vt cc0 c1 cabs cmin ccom cbl cfv co vt cv c2 cY cabs cfv
      csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co
      ccj cfv vt cv cmul co cmin co c1 c2 cY cabs cfv csqrt cfv cmul co c1 cY
      cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv vt cv cmul co
      cmul co cmin co cdiv co cmul co cmpt vq cv ccom cF wph vq cv cc0 c1 cabs
      cmin ccom cbl cfv co cA cmap co wcel cc0 vq cv cfv cc0 wceq cA cc vq cv
      cdv co cdm wss vt cc0 c1 cabs cmin ccom cbl cfv co vt cv c2 cY cabs cfv
      csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co
      ccj cfv vt cv cmul co cmin co c1 c2 cY cabs cfv csqrt cfv cmul co c1 cY
      cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv vt cv cmul co
      cmul co cmin co cdiv co cmul co cmpt vq cv ccom cF wceq w3a wa wa cc0 vq
      cv cfv cc0 wceq cA cc vq cv cdv co cdm wss vt cc0 c1 cabs cmin ccom cbl
      cfv co vt cv c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co
      cdiv co cY cY cabs cfv cdiv co ccj cfv vt cv cmul co cmin co c1 c2 cY
      cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs
      cfv cdiv co ccj cfv vt cv cmul co cmul co cmin co cdiv co cmul co cmpt
      vq cv ccom cF wceq wph vq cv cc0 c1 cabs cmin ccom cbl cfv co cA cmap co
      wcel cc0 vq cv cfv cc0 wceq cA cc vq cv cdv co cdm wss vt cc0 c1 cabs
      cmin ccom cbl cfv co vt cv c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs
      cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv vt cv cmul co cmin
      co c1 c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co
      cY cY cabs cfv cdiv co ccj cfv vt cv cmul co cmul co cmin co cdiv co
      cmul co cmpt vq cv ccom cF wceq w3a simprr simp3d fveq1d wph vq cv cc0
      c1 cabs cmin ccom cbl cfv co cA cmap co wcel cc0 vq cv cfv cc0 wceq cA
      cc vq cv cdv co cdm wss vt cc0 c1 cabs cmin ccom cbl cfv co vt cv c2 cY
      cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs
      cfv cdiv co ccj cfv vt cv cmul co cmin co c1 c2 cY cabs cfv csqrt cfv
      cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv
      vt cv cmul co cmul co cmin co cdiv co cmul co cmpt vq cv ccom cF wceq
      w3a wa wa cA cc0 c1 cabs cmin ccom cbl cfv co cX vt cc0 c1 cabs cmin
      ccom cbl cfv co vt cv c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv
      caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv vt cv cmul co cmin co c1
      c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cY cY
      cabs cfv cdiv co ccj cfv vt cv cmul co cmul co cmin co cdiv co cmul co
      cmpt vq cv wph vq cv cc0 c1 cabs cmin ccom cbl cfv co cA cmap co wcel
      cc0 vq cv cfv cc0 wceq cA cc vq cv cdv co cdm wss vt cc0 c1 cabs cmin
      ccom cbl cfv co vt cv c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv
      caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv vt cv cmul co cmin co c1
      c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cY cY
      cabs cfv cdiv co ccj cfv vt cv cmul co cmul co cmin co cdiv co cmul co
      cmpt vq cv ccom cF wceq w3a wa wa cA cc0 c1 cabs cmin ccom cbl cfv co vq
      cv wph vq cv cc0 c1 cabs cmin ccom cbl cfv co cA cmap co wcel cc0 vq cv
      cfv cc0 wceq cA cc vq cv cdv co cdm wss vt cc0 c1 cabs cmin ccom cbl cfv
      co vt cv c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv
      co cY cY cabs cfv cdiv co ccj cfv vt cv cmul co cmin co c1 c2 cY cabs
      cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs cfv
      cdiv co ccj cfv vt cv cmul co cmul co cmin co cdiv co cmul co cmpt vq cv
      ccom cF wceq w3a simprl elmaprd wph cX cA wcel vq cv cc0 c1 cabs cmin
      ccom cbl cfv co cA cmap co wcel cc0 vq cv cfv cc0 wceq cA cc vq cv cdv
      co cdm wss vt cc0 c1 cabs cmin ccom cbl cfv co vt cv c2 cY cabs cfv
      csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co
      ccj cfv vt cv cmul co cmin co c1 c2 cY cabs cfv csqrt cfv cmul co c1 cY
      cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv vt cv cmul co
      cmul co cmin co cdiv co cmul co cmpt vq cv ccom cF wceq w3a wa rmstep.x
      adantr fvco3d eqtr3d wph vq cv cc0 c1 cabs cmin ccom cbl cfv co cA cmap
      co wcel cc0 vq cv cfv cc0 wceq cA cc vq cv cdv co cdm wss vt cc0 c1 cabs
      cmin ccom cbl cfv co vt cv c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs
      cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv vt cv cmul co cmin
      co c1 c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co
      cY cY cabs cfv cdiv co ccj cfv vt cv cmul co cmul co cmin co cdiv co
      cmul co cmpt vq cv ccom cF wceq w3a wa wa wph cX vq cv cfv cc0 c1 cabs
      cmin ccom cbl cfv co wcel cX vq cv cfv vt cc0 c1 cabs cmin ccom cbl cfv
      co vt cv c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv
      co cY cY cabs cfv cdiv co ccj cfv vt cv cmul co cmin co c1 c2 cY cabs
      cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs cfv
      cdiv co ccj cfv vt cv cmul co cmul co cmin co cdiv co cmul co cmpt cfv
      cX vq cv cfv c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co
      cdiv co cY cY cabs cfv cdiv co ccj cfv cX vq cv cfv cmul co cmin co c1
      c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cY cY
      cabs cfv cdiv co ccj cfv cX vq cv cfv cmul co cmul co cmin co cdiv co
      cmul co wceq wph vq cv cc0 c1 cabs cmin ccom cbl cfv co cA cmap co wcel
      cc0 vq cv cfv cc0 wceq cA cc vq cv cdv co cdm wss vt cc0 c1 cabs cmin
      ccom cbl cfv co vt cv c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv
      caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv vt cv cmul co cmin co c1
      c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cY cY
      cabs cfv cdiv co ccj cfv vt cv cmul co cmul co cmin co cdiv co cmul co
      cmpt vq cv ccom cF wceq w3a wa simpl wph vq cv cc0 c1 cabs cmin ccom cbl
      cfv co cA cmap co wcel cc0 vq cv cfv cc0 wceq cA cc vq cv cdv co cdm wss
      vt cc0 c1 cabs cmin ccom cbl cfv co vt cv c2 cY cabs cfv csqrt cfv cmul
      co c1 cY cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv vt cv
      cmul co cmin co c1 c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc
      co cdiv co cY cY cabs cfv cdiv co ccj cfv vt cv cmul co cmul co cmin co
      cdiv co cmul co cmpt vq cv ccom cF wceq w3a wa wa cA cc0 c1 cabs cmin
      ccom cbl cfv co cX vq cv wph vq cv cc0 c1 cabs cmin ccom cbl cfv co cA
      cmap co wcel cc0 vq cv cfv cc0 wceq cA cc vq cv cdv co cdm wss vt cc0 c1
      cabs cmin ccom cbl cfv co vt cv c2 cY cabs cfv csqrt cfv cmul co c1 cY
      cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv vt cv cmul co
      cmin co c1 c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv
      co cY cY cabs cfv cdiv co ccj cfv vt cv cmul co cmul co cmin co cdiv co
      cmul co cmpt vq cv ccom cF wceq w3a wa wa cA cc0 c1 cabs cmin ccom cbl
      cfv co vq cv wph vq cv cc0 c1 cabs cmin ccom cbl cfv co cA cmap co wcel
      cc0 vq cv cfv cc0 wceq cA cc vq cv cdv co cdm wss vt cc0 c1 cabs cmin
      ccom cbl cfv co vt cv c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv
      caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv vt cv cmul co cmin co c1
      c2 cY cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cY cY
      cabs cfv cdiv co ccj cfv vt cv cmul co cmul co cmin co cdiv co cmul co
      cmpt vq cv ccom cF wceq w3a simprl elmaprd wph cX cA wcel vq cv cc0 c1
      cabs cmin ccom cbl cfv co cA cmap co wcel cc0 vq cv cfv cc0 wceq cA cc
      vq cv cdv co cdm wss vt cc0 c1 cabs cmin ccom cbl cfv co vt cv c2 cY
      cabs cfv csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs
      cfv cdiv co ccj cfv vt cv cmul co cmin co c1 c2 cY cabs cfv csqrt cfv
      cmul co c1 cY cabs cfv caddc co cdiv co cY cY cabs cfv cdiv co ccj cfv
      vt cv cmul co cmul co cmin co cdiv co cmul co cmpt vq cv ccom cF wceq
      w3a wa rmstep.x adantr ffvelcdmd wph cX vq cv cfv cc0 c1 cabs cmin ccom
      cbl cfv co wcel wa vt cY cY cabs cfv cdiv co ccj cfv c2 cY cabs cfv
      csqrt cfv cmul co c1 cY cabs cfv caddc co cdiv co cX vq cv cfv wph cX vq
      cv cfv cc0 c1 cabs cmin ccom cbl cfv co wcel wa cY cabs cfv wph cX vq cv
      cfv cc0 c1 cabs cmin ccom cbl cfv co wcel wa cY wph cY cc wcel cX vq cv
      cfv cc0 c1 cabs cmin ccom cbl cfv co wcel wph cF cY wph cA cc0 c1 cabs
      cmin ccom cbl cfv co cC cF vd vl rmstep.def rmstep.oa cc0 c1 cabs cmin
      ccom cbl cfv co ccnfld ctopn cfv wcel wph rmdkbop a1i rmstep.f rmstep.z
      rmpairz rmstep.om rmmisscn adantr abscld wph cX vq cv cfv cc0 c1 cabs
      cmin ccom cbl cfv co wcel wa cY cabs cfv wph cX vq cv cfv cc0 c1 cabs
      cmin ccom cbl cfv co wcel wa cY wph cY cc wcel cX vq cv cfv cc0 c1 cabs
      cmin ccom cbl cfv co wcel wph cF cY wph cA cc0 c1 cabs cmin ccom cbl cfv
      co cC cF vd vl rmstep.def rmstep.oa cc0 c1 cabs cmin ccom cbl cfv co
      ccnfld ctopn cfv wcel wph rmdkbop a1i rmstep.f rmstep.z rmpairz
      rmstep.om rmmisscn adantr wph cY cc0 wne cX vq cv cfv cc0 c1 cabs cmin
      ccom cbl cfv co wcel wph cF cY wph cA cc0 c1 cabs cmin ccom cbl cfv co
      cC cF vd vl rmstep.def rmstep.oa cc0 c1 cabs cmin ccom cbl cfv co ccnfld
      ctopn cfv wcel wph rmdkbop a1i rmstep.f rmstep.z rmpairz rmstep.om
      rmmissnz adantr absrpcld rpgt0d wph cY cabs cfv c1 clt wbr cX vq cv cfv
      cc0 c1 cabs cmin ccom cbl cfv co wcel wph cF cY wph cA cc0 c1 cabs cmin
      ccom cbl cfv co cC cF vd vl rmstep.def rmstep.oa cc0 c1 cabs cmin ccom
      cbl cfv co ccnfld ctopn cfv wcel wph rmdkbop a1i rmstep.f rmstep.z
      rmpairz rmstep.om rmmisslt adantr rmrtre wph cX vq cv cfv cc0 c1 cabs
      cmin ccom cbl cfv co wcel wa cc0 c2 cY cabs cfv csqrt cfv cmul co c1 cY
      cabs cfv caddc co cdiv co cc0 cr wcel wph cX vq cv cfv cc0 c1 cabs cmin
      ccom cbl cfv co wcel wa 0re a1i wph cX vq cv cfv cc0 c1 cabs cmin ccom
      cbl cfv co wcel wa cY cabs cfv wph cX vq cv cfv cc0 c1 cabs cmin ccom
      cbl cfv co wcel wa cY wph cY cc wcel cX vq cv cfv cc0 c1 cabs cmin ccom
      cbl cfv co wcel wph cF cY wph cA cc0 c1 cabs cmin ccom cbl cfv co cC cF
      vd vl rmstep.def rmstep.oa cc0 c1 cabs cmin ccom cbl cfv co ccnfld ctopn
      cfv wcel wph rmdkbop a1i rmstep.f rmstep.z rmpairz rmstep.om rmmisscn
      adantr abscld wph cX vq cv cfv cc0 c1 cabs cmin ccom cbl cfv co wcel wa
      cY cabs cfv wph cX vq cv cfv cc0 c1 cabs cmin ccom cbl cfv co wcel wa cY
      wph cY cc wcel cX vq cv cfv cc0 c1 cabs cmin ccom cbl cfv co wcel wph cF
      cY wph cA cc0 c1 cabs cmin ccom cbl cfv co cC cF vd vl rmstep.def
      rmstep.oa cc0 c1 cabs cmin ccom cbl cfv co ccnfld ctopn cfv wcel wph
      rmdkbop a1i rmstep.f rmstep.z rmpairz rmstep.om rmmisscn adantr wph cY
      cc0 wne cX vq cv cfv cc0 c1 cabs cmin ccom cbl cfv co wcel wph cF cY wph
      cA cc0 c1 cabs cmin ccom cbl cfv co cC cF vd vl rmstep.def rmstep.oa cc0
      c1 cabs cmin ccom cbl cfv co ccnfld ctopn cfv wcel wph rmdkbop a1i
      rmstep.f rmstep.z rmpairz rmstep.om rmmissnz adantr absrpcld rpgt0d wph
      cY cabs cfv c1 clt wbr cX vq cv cfv cc0 c1 cabs cmin ccom cbl cfv co
      wcel wph cF cY wph cA cc0 c1 cabs cmin ccom cbl cfv co cC cF vd vl
      rmstep.def rmstep.oa cc0 c1 cabs cmin ccom cbl cfv co ccnfld ctopn cfv
      wcel wph rmdkbop a1i rmstep.f rmstep.z rmpairz rmstep.om rmmisslt adantr
      rmrtre wph cX vq cv cfv cc0 c1 cabs cmin ccom cbl cfv co wcel wa cY cabs
      cfv wph cX vq cv cfv cc0 c1 cabs cmin ccom cbl cfv co wcel wa cY wph cY
      cc wcel cX vq cv cfv cc0 c1 cabs cmin ccom cbl cfv co wcel wph cF cY wph
      cA cc0 c1 cabs cmin ccom cbl cfv co cC cF vd vl rmstep.def rmstep.oa cc0
      c1 cabs cmin ccom cbl cfv co ccnfld ctopn cfv wcel wph rmdkbop a1i
      rmstep.f rmstep.z rmpairz rmstep.om rmmisscn adantr abscld wph cX vq cv
      cfv cc0 c1 cabs cmin ccom cbl cfv co wcel wa cY cabs cfv wph cX vq cv
      cfv cc0 c1 cabs cmin ccom cbl cfv co wcel wa cY wph cY cc wcel cX vq cv
      cfv cc0 c1 cabs cmin ccom cbl cfv co wcel wph cF cY wph cA cc0 c1 cabs
      cmin ccom cbl cfv co cC cF vd vl rmstep.def rmstep.oa cc0 c1 cabs cmin
      ccom cbl cfv co ccnfld ctopn cfv wcel wph rmdkbop a1i rmstep.f rmstep.z
      rmpairz rmstep.om rmmisscn adantr wph cY cc0 wne cX vq cv cfv cc0 c1
      cabs cmin ccom cbl cfv co wcel wph cF cY wph cA cc0 c1 cabs cmin ccom
      cbl cfv co cC cF vd vl rmstep.def rmstep.oa cc0 c1 cabs cmin ccom cbl
      cfv co ccnfld ctopn cfv wcel wph rmdkbop a1i rmstep.f rmstep.z rmpairz
      rmstep.om rmmissnz adantr absrpcld rpgt0d wph cY cabs cfv c1 clt wbr cX
      vq cv cfv cc0 c1 cabs cmin ccom cbl cfv co wcel wph cF cY wph cA cc0 c1
      cabs cmin ccom cbl cfv co cC cF vd vl rmstep.def rmstep.oa cc0 c1 cabs
      cmin ccom cbl cfv co ccnfld ctopn cfv wcel wph rmdkbop a1i rmstep.f
      rmstep.z rmpairz rmstep.om rmmisslt adantr rmrtpos ltled wph cX vq cv
      cfv cc0 c1 cabs cmin ccom cbl cfv co wcel wa cY cabs cfv wph cX vq cv
      cfv cc0 c1 cabs cmin ccom cbl cfv co wcel wa cY wph cY cc wcel cX vq cv
      cfv cc0 c1 cabs cmin ccom cbl cfv co wcel wph cF cY wph cA cc0 c1 cabs
      cmin ccom cbl cfv co cC cF vd vl rmstep.def rmstep.oa cc0 c1 cabs cmin
      ccom cbl cfv co ccnfld ctopn cfv wcel wph rmdkbop a1i rmstep.f rmstep.z
      rmpairz rmstep.om rmmisscn adantr abscld wph cX vq cv cfv cc0 c1 cabs
      cmin ccom cbl cfv co wcel wa cY cabs cfv wph cX vq cv cfv cc0 c1 cabs
      cmin ccom cbl cfv co wcel wa cY wph cY cc wcel cX vq cv cfv cc0 c1 cabs
      cmin ccom cbl cfv co wcel wph cF cY wph cA cc0 c1 cabs cmin ccom cbl cfv
      co cC cF vd vl rmstep.def rmstep.oa cc0 c1 cabs cmin ccom cbl cfv co
      ccnfld ctopn cfv wcel wph rmdkbop a1i rmstep.f rmstep.z rmpairz
      rmstep.om rmmisscn adantr wph cY cc0 wne cX vq cv cfv cc0 c1 cabs cmin
      ccom cbl cfv co wcel wph cF cY wph cA cc0 c1 cabs cmin ccom cbl cfv co
      cC cF vd vl rmstep.def rmstep.oa cc0 c1 cabs cmin ccom cbl cfv co ccnfld
      ctopn cfv wcel wph rmdkbop a1i rmstep.f rmstep.z rmpairz rmstep.om
      rmmissnz adantr absrpcld rpgt0d wph cY cabs cfv c1 clt wbr cX vq cv cfv
      cc0 c1 cabs cmin ccom cbl cfv co wcel wph cF cY wph cA cc0 c1 cabs cmin
      ccom cbl cfv co cC cF vd vl rmstep.def rmstep.oa cc0 c1 cabs cmin ccom
      cbl cfv co ccnfld ctopn cfv wcel wph rmdkbop a1i rmstep.f rmstep.z
      rmpairz rmstep.om rmmisslt adantr rmrate wph cX vq cv cfv cc0 c1 cabs
      cmin ccom cbl cfv co wcel wa cY wph cY cc wcel cX vq cv cfv cc0 c1 cabs
      cmin ccom cbl cfv co wcel wph cF cY wph cA cc0 c1 cabs cmin ccom cbl cfv
      co cC cF vd vl rmstep.def rmstep.oa cc0 c1 cabs cmin ccom cbl cfv co
      ccnfld ctopn cfv wcel wph rmdkbop a1i rmstep.f rmstep.z rmpairz
      rmstep.om rmmisscn adantr wph cY cc0 wne cX vq cv cfv cc0 c1 cabs cmin
      ccom cbl cfv co wcel wph cF cY wph cA cc0 c1 cabs cmin ccom cbl cfv co
      cC cF vd vl rmstep.def rmstep.oa cc0 c1 cabs cmin ccom cbl cfv co ccnfld
      ctopn cfv wcel wph rmdkbop a1i rmstep.f rmstep.z rmpairz rmstep.om
      rmmissnz adantr rmexargcl wph cX vq cv cfv cc0 c1 cabs cmin ccom cbl cfv
      co wcel wa cY wph cY cc wcel cX vq cv cfv cc0 c1 cabs cmin ccom cbl cfv
      co wcel wph cF cY wph cA cc0 c1 cabs cmin ccom cbl cfv co cC cF vd vl
      rmstep.def rmstep.oa cc0 c1 cabs cmin ccom cbl cfv co ccnfld ctopn cfv
      wcel wph rmdkbop a1i rmstep.f rmstep.z rmpairz rmstep.om rmmisscn adantr
      wph cY cc0 wne cX vq cv cfv cc0 c1 cabs cmin ccom cbl cfv co wcel wph cF
      cY wph cA cc0 c1 cabs cmin ccom cbl cfv co cC cF vd vl rmstep.def
      rmstep.oa cc0 c1 cabs cmin ccom cbl cfv co ccnfld ctopn cfv wcel wph
      rmdkbop a1i rmstep.f rmstep.z rmpairz rmstep.om rmmissnz adantr rmexarg
      wph cX vq cv cfv cc0 c1 cabs cmin ccom cbl cfv co wcel simpr rmblfv
      syl2anc eqtrd rspcedvdw rexlimddv $.
$}

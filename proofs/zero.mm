${
  $d A w $.
  $( The complex derivative of the zero function on an open set is zero. $)
  rmzerod $p |- ( A e. ( TopOpen ` CCfld ) -> ( CC _D ( w e. A |-> 0 ) ) = ( w
    e. A |-> 0 ) ) $=
    cA ccnfld ctopn cfv wcel vw cA cc0 cc cc cr cc cpr wcel cA ccnfld ctopn
      cfv wcel cnelprrecn a1i cA ccnfld ctopn cfv wcel cA ccnfld ctopn cfv
      ccnfld ctopn cfv cc crest co cA ccnfld ctopn cfv wcel id ccnfld ctopn
      cfv ctop wcel ccnfld ctopn cfv cc crest co ccnfld ctopn cfv wceq ccnfld
      ctopn cfv ccnfld ctopn cfv eqid cnfldtop ccnfld ctopn cfv ctop cc
      unicntop restid ax-mp eleqtrrdi cc0 cc wcel cA ccnfld ctopn cfv wcel 0cn
      a1i dvmptconst $.
  rmzerof $p |- ( T. -> ( w e. A |-> 0 ) : A --> ( 0 ( ball ` ( abs o. - ) ) 1
    ) ) $=
    wtru vw cA cc0 cc0 c1 cabs cmin ccom cbl cfv co cc0 cc0 c1 cabs cmin ccom
      cbl cfv co wcel wtru vw cv cA wcel wa rmdkb0 a1i fmpttd $.
$}

${
  $d w A $.
  $d w X $.
  rmzeroval $p |- ( X e. A -> ( ( w e. A |-> 0 ) ` X ) = 0 ) $=
    cX cA wcel vw cX cc0 cc0 cA vw cA cc0 cmpt cc cX cA wcel vw cA cc0 cmpt
      eqidd cX cA wcel vw cv cX wceq wa cc0 eqidd cX cA wcel id cc0 cc wcel cX
      cA wcel 0cn a1i fvmptd $.
$}

${
  $d w A $.
  $d w r $.
  $d r A $.
  rmzeroN.op $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmzeroN.z $e |- ( ph -> 0 e. A ) $.
  $( A fixed reference member of the normalized family for the
    derivative-difference estimate. $)
  rmzeron $p |- ( ph -> ( w e. A |-> 0 ) e. { r e. ( ( 0 ( ball ` ( abs o. - )
    ) 1 ) ^m A ) | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } ) $=
    wph cA vw cA cc0 cmpt vr cA cc0 c1 cabs cmin ccom cbl cfv co vw cA cc0
      cmpt wf wph wtru cA cc0 c1 cabs cmin ccom cbl cfv co vw cA cc0 cmpt wf
      tru vw cA rmzerof ax-mp a1i wph cc0 cA wcel cc0 vw cA cc0 cmpt cfv cc0
      wceq rmzeroN.z vw cA cc0 rmzeroval syl wph cA cA cc vw cA cc0 cmpt cdv
      co cdm cA ssid wph cc vw cA cc0 cmpt cdv co cdm vw cA cc0 cmpt cdm cA
      wph cc vw cA cc0 cmpt cdv co vw cA cc0 cmpt wph cA ccnfld ctopn cfv wcel
      cc vw cA cc0 cmpt cdv co vw cA cc0 cmpt wceq rmzeroN.op vw cA rmzerod
      syl dmeqd vw cA cc0 vw cA cc0 cmpt c0ex vw cA cc0 cmpt eqid dmmpti
      eqtrdi sseqtrrid rmbllmin $.
$}

${
  $d w A $.
  $d w X $.
  $d r A $.
  $d r F $.
  rmzerol.f $e |- ( ph -> F e. { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m A )
    | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } ) $.
  rmzerol.x $e |- ( ph -> X e. A ) $.
  rmzerol $p |- ( ph -> ( abs ` ( ( F ` X ) - ( ( w e. A |-> 0 ) ` X ) ) ) < 1
    ) $=
    wph cX cF cfv cX vw cA cc0 cmpt cfv cmin co cabs cfv cX cF cfv cabs cfv c1
      clt wph cX cF cfv cX vw cA cc0 cmpt cfv cmin co cX cF cfv cabs wph cX cF
      cfv cX vw cA cc0 cmpt cfv cmin co cX cF cfv cc0 cmin co cX cF cfv wph cX
      vw cA cc0 cmpt cfv cc0 cX cF cfv cmin wph cX cA wcel cX vw cA cc0 cmpt
      cfv cc0 wceq rmzerol.x vw cA cX rmzeroval syl oveq2d wph cX cF cfv wph
      cX cF cfv cc wcel cX cF cfv cabs cfv c1 clt wbr wph cX cF cfv cc0 c1
      cabs cmin ccom cbl cfv co wcel cX cF cfv cc wcel cX cF cfv cabs cfv c1
      clt wbr wa wph cA cc0 c1 cabs cmin ccom cbl cfv co cX cF wph cA cF vr
      rmzerol.f rmbllmf rmzerol.x ffvelcdmd cX cF cfv rmdkbel sylib simpld
      subid1d eqtrd fveq2d wph cX cF cfv cc wcel cX cF cfv cabs cfv c1 clt wbr
      wph cX cF cfv cc0 c1 cabs cmin ccom cbl cfv co wcel cX cF cfv cc wcel cX
      cF cfv cabs cfv c1 clt wbr wa wph cA cc0 c1 cabs cmin ccom cbl cfv co cX
      cF wph cA cF vr rmzerol.f rmbllmf rmzerol.x ffvelcdmd cX cF cfv rmdkbel
      sylib simprd eqbrtrd $.
  rmzerol.op $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmzerol.c $e |- ( ph -> C e. RR+ ) $.
  rmzerol.b $e |- ( ph -> ( abs ` ( ( ( CC _D F ) ` X ) - ( ( CC _D ( w e. A
    |-> 0 ) ) ` X ) ) ) < ( C x. 1 ) ) $.
  $( Comparison with zero removes the difference and gives a uniform
    derivative bound. $)
  rmzerosub $p |- ( ph -> ( abs ` ( ( CC _D F ) ` X ) ) <_ C ) $=
    wph cX cc cF cdv co cfv cabs cfv cC wph cX cc cF cdv co cfv wph cc cF cdv
      co cdm cc cX cc cF cdv co cc cF cdv co cdm cc cc cF cdv co wf wph cF
      dvfcn a1i wph cA cc cF cdv co cdm cX wph cA cF vr rmzerol.f rmbllmhol
      rmzerol.x sseldd ffvelcdmd abscld wph cC rmzerol.c rpred wph cX cc cF
      cdv co cfv cX cc vw cA cc0 cmpt cdv co cfv cmin co cabs cfv cC c1 cmul
      co clt wbr cX cc cF cdv co cfv cabs cfv cC clt wbr rmzerol.b wph cX cc
      cF cdv co cfv cX cc vw cA cc0 cmpt cdv co cfv cmin co cabs cfv cX cc cF
      cdv co cfv cabs cfv cC c1 cmul co cC clt wph cX cc cF cdv co cfv cX cc
      vw cA cc0 cmpt cdv co cfv cmin co cX cc cF cdv co cfv cabs wph cX cc cF
      cdv co cfv cX cc vw cA cc0 cmpt cdv co cfv cmin co cX cc cF cdv co cfv
      cc0 cmin co cX cc cF cdv co cfv wph cX cc vw cA cc0 cmpt cdv co cfv cc0
      cX cc cF cdv co cfv cmin wph cX cc vw cA cc0 cmpt cdv co cfv cX vw cA
      cc0 cmpt cfv cc0 wph cX cc vw cA cc0 cmpt cdv co vw cA cc0 cmpt wph cA
      ccnfld ctopn cfv wcel cc vw cA cc0 cmpt cdv co vw cA cc0 cmpt wceq
      rmzerol.op vw cA rmzerod syl fveq1d wph cX cA wcel cX vw cA cc0 cmpt cfv
      cc0 wceq rmzerol.x vw cA cX rmzeroval syl eqtrd oveq2d wph cX cc cF cdv
      co cfv wph cc cF cdv co cdm cc cX cc cF cdv co cc cF cdv co cdm cc cc cF
      cdv co wf wph cF dvfcn a1i wph cA cc cF cdv co cdm cX wph cA cF vr
      rmzerol.f rmbllmhol rmzerol.x sseldd ffvelcdmd subid1d eqtrd fveq2d wph
      cC wph cC wph cC rmzerol.c rpred recnd mulridd breq12d mpbid ltled $.
$}

${
  rmanes.1 $e |- ( ph -> X e. CC ) $.
  rmanes.2 $e |- ( ph -> T e. RR+ ) $.
  $( Complex-valuedness of the rescaling. $)
  rmanesc $p |- ( ph -> ( ( 1 / T ) x. X ) e. CC ) $=
    wph c1 cT cdiv co cX wph c1 cT cdiv co wph c1 cT c1 crp wcel wph 1rp a1i
      rmanes.2 rpdivcld rpcnd rmanes.1 mulcld $.
  $( Positive rescaling commutes with the modulus. $)
  rmanesa $p |- ( ph -> ( abs ` ( ( 1 / T ) x. X ) ) = ( ( abs ` X ) / T ) )
    $=
    wph cX cT cdiv co cabs cfv c1 cT cdiv co cX cmul co cabs cfv cX cabs cfv
      cT cdiv co wph cX cT cdiv co c1 cT cdiv co cX cmul co cabs wph cX cT
      rmanes.1 wph cT rmanes.2 rpcnd wph cT rmanes.2 rpne0d divrec2d fveq2d
      wph cX cT cdiv co cabs cfv cX cabs cfv cT cabs cfv cdiv co cX cabs cfv
      cT cdiv co wph cX cT rmanes.1 wph cT rmanes.2 rpcnd wph cT rmanes.2
      rpne0d absdivd wph cT cabs cfv cT cX cabs cfv cdiv wph cT wph cT
      rmanes.2 rpred wph cT rmanes.2 rpge0d absidd oveq2d eqtrd eqtr3d $.
  rmanes.l $e |- ( ph -> ( abs ` X ) < T ) $.
  $( Rescale a value of modulus smaller than the tolerance into the unit disk.
    $)
  rmanesu $p |- ( ph -> ( ( 1 / T ) x. X ) e. ( 0 ( ball ` ( abs o. - ) ) 1 )
    ) $=
    wph c1 cT cdiv co cX cmul co cc wcel c1 cT cdiv co cX cmul co cabs cfv c1
      clt wbr c1 cT cdiv co cX cmul co cc0 c1 cabs cmin ccom cbl cfv co wcel
      wph cT cX rmanes.1 rmanes.2 rmanesc wph c1 cT cdiv co cX cmul co cabs
      cfv cX cabs cfv cT cdiv co c1 clt wph cT cX rmanes.1 rmanes.2 rmanesa
      wph cX cabs cfv cT cdiv co cT cT cdiv co c1 clt wph cX cabs cfv cT clt
      wbr cX cabs cfv cT cdiv co cT cT cdiv co clt wbr rmanes.l wph cX cabs
      cfv cT cT wph cX rmanes.1 abscld wph cT rmanes.2 rpred rmanes.2 ltdiv1d
      mpbid wph cT wph cT rmanes.2 rpcnd wph cT rmanes.2 rpne0d dividd breqtrd
      eqbrtrd c1 cT cdiv co cX cmul co rmdkbel sylanbrc $.
$}

${
  rmanesb.1 $e |- ( ph -> X e. CC ) $.
  rmanesb.2 $e |- ( ph -> T e. RR+ ) $.
  rmanesb.3 $e |- ( ph -> R e. RR+ ) $.
  rmanesb.4 $e |- ( ph -> ( abs ` ( ( ( 1 / T ) x. X ) x. R ) ) <_ 8 ) $.
  $( Restore both scales. Replacing eight by nine makes the derivative
    estimate strict. $)
  rmanesbd $p |- ( ph -> ( abs ` X ) < ( ( 9 / R ) x. T ) ) $=
    wph cX cabs cfv cT cdiv co c9 cR cdiv co clt wbr cX cabs cfv c9 cR cdiv co
      cT cmul co clt wbr wph cX cabs cfv cT cdiv co cR cmul co c9 clt wbr cX
      cabs cfv cT cdiv co c9 cR cdiv co clt wbr wph cX cabs cfv cT cdiv co cR
      cmul co c8 c9 wph cX cabs cfv cT cdiv co cR wph cX cabs cfv cT wph cX
      rmanesb.1 abscld wph cT rmanesb.2 rpred wph cT rmanesb.2 rpne0d redivcld
      wph cR rmanesb.3 rpred remulcld c8 cr wcel wph 8re a1i c9 cr wcel wph
      9re a1i wph c1 cT cdiv co cX cmul co cR cmul co cabs cfv cX cabs cfv cT
      cdiv co cR cmul co c8 cle wph c1 cT cdiv co cX cmul co cR cmul co cabs
      cfv c1 cT cdiv co cX cmul co cabs cfv cR cabs cfv cmul co cX cabs cfv cT
      cdiv co cR cmul co wph c1 cT cdiv co cX cmul co cR wph cT cX rmanesb.1
      rmanesb.2 rmanesc wph cR rmanesb.3 rpcnd absmuld wph c1 cT cdiv co cX
      cmul co cabs cfv cX cabs cfv cT cdiv co cR cabs cfv cR cmul wph cT cX
      rmanesb.1 rmanesb.2 rmanesa wph cR wph cR rmanesb.3 rpred wph cR
      rmanesb.3 rpge0d absidd oveq12d eqtrd rmanesb.4 eqbrtrrd c8 c9 clt wbr
      wph 8lt9 a1i lelttrd wph cX cabs cfv cT cdiv co c9 cR wph cX cabs cfv cT
      wph cX rmanesb.1 abscld wph cT rmanesb.2 rpred wph cT rmanesb.2 rpne0d
      redivcld c9 cr wcel wph 9re a1i rmanesb.3 ltmuldivd mpbid wph cX cabs
      cfv c9 cR cdiv co cT wph cX rmanesb.1 abscld wph c9 cR cdiv co wph c9 cR
      c9 crp wcel wph 9rp a1i rmanesb.3 rpdivcld rpred rmanesb.2 ltdivmul2d
      mpbid $.
$}

${
  $d r A $.
  $d r F $.
  $d a A $.
  $d a F $.
  rmaned.f $e |- ( ph -> F e. { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m A )
    | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } ) $.
  $( The derivative of a normalized map is a complex-valued function on the
    original domain. $)
  rmanedc $p |- ( ph -> ( CC _D F ) : A --> CC ) $=
    wph cc cF cdv co cdm cc cc cF cdv co wf cA cc cc cF cdv co wf cc cF cdv co
      cdm cc cc cF cdv co wf wph cF dvfcn a1i wph cc cF cdv co cdm cA cc cc cF
      cdv co wph cA cc cF wph cA cc0 c1 cabs cmin ccom cbl cfv co cc cF wph cA
      cc0 c1 cabs cmin ccom cbl cfv co cF wph cF cc0 c1 cabs cmin ccom cbl cfv
      co cA cmap co wcel cc0 cF cfv cc0 wceq cA cc cF cdv co cdm wss wa wph cF
      cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin
      ccom cbl cfv co cA cmap co crab wcel cF cc0 c1 cabs cmin ccom cbl cfv co
      cA cmap co wcel cc0 cF cfv cc0 wceq cA cc cF cdv co cdm wss wa wa
      rmaned.f cA cF vr rmexnormel sylib simpld elmaprd cc0 c1 cabs cmin ccom
      cbl cfv co cc wss wph rmdkbss a1i fssd wph cc0 cF cfv cc0 wceq cA cc cF
      cdv co cdm wss wph cF cc0 c1 cabs cmin ccom cbl cfv co cA cmap co wcel
      cc0 cF cfv cc0 wceq cA cc cF cdv co cdm wss wa wph cF cc0 vr cv cfv cc0
      wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co
      cA cmap co crab wcel cF cc0 c1 cabs cmin ccom cbl cfv co cA cmap co wcel
      cc0 cF cfv cc0 wceq cA cc cF cdv co cdm wss wa wa rmaned.f cA cF vr
      rmexnormel sylib simprd simprd rmandmeq feq2d mpbid $.
  $( Expose a normalized map and its derivative in maps-to notation. $)
  rmanedm $p |- ( ph -> ( CC _D ( a e. A |-> ( F ` a ) ) ) = ( a e. A |-> ( (
    CC _D F ) ` a ) ) ) $=
    wph cc cF cdv co cc va cA va cv cF cfv cmpt cdv co va cA va cv cc cF cdv
      co cfv cmpt wph cF va cA va cv cF cfv cmpt cc cdv wph va cA cc cF wph cA
      cc0 c1 cabs cmin ccom cbl cfv co cc cF wph cA cc0 c1 cabs cmin ccom cbl
      cfv co cF wph cF cc0 c1 cabs cmin ccom cbl cfv co cA cmap co wcel cc0 cF
      cfv cc0 wceq cA cc cF cdv co cdm wss wa wph cF cc0 vr cv cfv cc0 wceq cA
      cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap
      co crab wcel cF cc0 c1 cabs cmin ccom cbl cfv co cA cmap co wcel cc0 cF
      cfv cc0 wceq cA cc cF cdv co cdm wss wa wa rmaned.f cA cF vr rmexnormel
      sylib simpld elmaprd cc0 c1 cabs cmin ccom cbl cfv co cc wss wph rmdkbss
      a1i fssd feqmptd oveq2d wph va cA cc cc cF cdv co wph cA cF vr rmaned.f
      rmanedc feqmptd eqtr3d $.
$}

${
  $d r a $.
  $d r A $.
  $d r F $.
  $d r G $.
  $d a ph $.
  $d a A $.
  $d a F $.
  $d a G $.
  $d a T $.
  $d a Z $.
  rmaned.1 $e |- ( ph -> F e. { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m A )
    | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } ) $.
  rmaned.2 $e |- ( ph -> G e. { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m A )
    | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } ) $.
  rmaned.3 $e |- ( ph -> T e. RR+ ) $.
  $( Differentiate the rescaled pointwise difference of the two maps. $)
  rmanedv $p |- ( ph -> ( CC _D ( a e. A |-> ( ( 1 / T ) x. ( ( F ` a ) - ( G
    ` a ) ) ) ) ) = ( a e. A |-> ( ( 1 / T ) x. ( ( ( CC _D F ) ` a ) - ( ( CC
    _D G ) ` a ) ) ) ) ) $=
    wph va va cv cF cfv va cv cG cfv cmin co va cv cc cF cdv co cfv va cv cc
      cG cdv co cfv cmin co c1 cT cdiv co cc cc cA cc cr cc cpr wcel wph
      cnelprrecn a1i wph va cv cA wcel wa va cv cF cfv va cv cG cfv wph cA cc
      va cv cF wph cA cc0 c1 cabs cmin ccom cbl cfv co cc cF wph cA cc0 c1
      cabs cmin ccom cbl cfv co cF wph cF cc0 c1 cabs cmin ccom cbl cfv co cA
      cmap co wcel cc0 cF cfv cc0 wceq cA cc cF cdv co cdm wss wa wph cF cc0
      vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin
      ccom cbl cfv co cA cmap co crab wcel cF cc0 c1 cabs cmin ccom cbl cfv co
      cA cmap co wcel cc0 cF cfv cc0 wceq cA cc cF cdv co cdm wss wa wa
      rmaned.1 cA cF vr rmexnormel sylib simpld elmaprd cc0 c1 cabs cmin ccom
      cbl cfv co cc wss wph rmdkbss a1i fssd ffvelcdmda wph cA cc va cv cG wph
      cA cc0 c1 cabs cmin ccom cbl cfv co cc cG wph cA cc0 c1 cabs cmin ccom
      cbl cfv co cG wph cG cc0 c1 cabs cmin ccom cbl cfv co cA cmap co wcel
      cc0 cG cfv cc0 wceq cA cc cG cdv co cdm wss wa wph cG cc0 vr cv cfv cc0
      wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co
      cA cmap co crab wcel cG cc0 c1 cabs cmin ccom cbl cfv co cA cmap co wcel
      cc0 cG cfv cc0 wceq cA cc cG cdv co cdm wss wa wa rmaned.2 cA cG vr
      rmexnormel sylib simpld elmaprd cc0 c1 cabs cmin ccom cbl cfv co cc wss
      wph rmdkbss a1i fssd ffvelcdmda subcld wph va cv cA wcel wa va cv cc cF
      cdv co cfv va cv cc cG cdv co cfv wph cA cc va cv cc cF cdv co wph cA cF
      vr rmaned.1 rmanedc ffvelcdmda wph cA cc va cv cc cG cdv co wph cA cG vr
      rmaned.2 rmanedc ffvelcdmda subcld wph va va cv cF cfv va cv cc cF cdv
      co cfv va cv cG cfv va cv cc cG cdv co cfv cc cc cc cA cc cr cc cpr wcel
      wph cnelprrecn a1i wph cA cc va cv cF wph cA cc0 c1 cabs cmin ccom cbl
      cfv co cc cF wph cA cc0 c1 cabs cmin ccom cbl cfv co cF wph cF cc0 c1
      cabs cmin ccom cbl cfv co cA cmap co wcel cc0 cF cfv cc0 wceq cA cc cF
      cdv co cdm wss wa wph cF cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm
      wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab wcel cF cc0
      c1 cabs cmin ccom cbl cfv co cA cmap co wcel cc0 cF cfv cc0 wceq cA cc
      cF cdv co cdm wss wa wa rmaned.1 cA cF vr rmexnormel sylib simpld
      elmaprd cc0 c1 cabs cmin ccom cbl cfv co cc wss wph rmdkbss a1i fssd
      ffvelcdmda wph cA cc va cv cc cF cdv co wph cA cF vr rmaned.1 rmanedc
      ffvelcdmda wph cA cF vr va rmaned.1 rmanedm wph cA cc va cv cG wph cA
      cc0 c1 cabs cmin ccom cbl cfv co cc cG wph cA cc0 c1 cabs cmin ccom cbl
      cfv co cG wph cG cc0 c1 cabs cmin ccom cbl cfv co cA cmap co wcel cc0 cG
      cfv cc0 wceq cA cc cG cdv co cdm wss wa wph cG cc0 vr cv cfv cc0 wceq cA
      cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap
      co crab wcel cG cc0 c1 cabs cmin ccom cbl cfv co cA cmap co wcel cc0 cG
      cfv cc0 wceq cA cc cG cdv co cdm wss wa wa rmaned.2 cA cG vr rmexnormel
      sylib simpld elmaprd cc0 c1 cabs cmin ccom cbl cfv co cc wss wph rmdkbss
      a1i fssd ffvelcdmda wph cA cc va cv cc cG cdv co wph cA cG vr rmaned.2
      rmanedc ffvelcdmda wph cA cG vr va rmaned.2 rmanedm dvmptsub wph c1 cT
      cdiv co wph c1 cT c1 crp wcel wph 1rp a1i rmaned.3 rpdivcld rpcnd
      dvmptcmul $.
  $( The rescaled difference is complex-valued on the full domain. $)
  rmanef $p |- ( ph -> ( a e. A |-> ( ( 1 / T ) x. ( ( F ` a ) - ( G ` a ) ) )
    ) : A --> CC ) $=
    wph va cA c1 cT cdiv co va cv cF cfv va cv cG cfv cmin co cmul co cc wph
      va cv cA wcel wa cT va cv cF cfv va cv cG cfv cmin co wph va cv cA wcel
      wa va cv cF cfv va cv cG cfv wph cA cc va cv cF wph cA cc0 c1 cabs cmin
      ccom cbl cfv co cc cF wph cA cc0 c1 cabs cmin ccom cbl cfv co cF wph cF
      cc0 c1 cabs cmin ccom cbl cfv co cA cmap co wcel cc0 cF cfv cc0 wceq cA
      cc cF cdv co cdm wss wa wph cF cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co
      cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab wcel cF
      cc0 c1 cabs cmin ccom cbl cfv co cA cmap co wcel cc0 cF cfv cc0 wceq cA
      cc cF cdv co cdm wss wa wa rmaned.1 cA cF vr rmexnormel sylib simpld
      elmaprd cc0 c1 cabs cmin ccom cbl cfv co cc wss wph rmdkbss a1i fssd
      ffvelcdmda wph cA cc va cv cG wph cA cc0 c1 cabs cmin ccom cbl cfv co cc
      cG wph cA cc0 c1 cabs cmin ccom cbl cfv co cG wph cG cc0 c1 cabs cmin
      ccom cbl cfv co cA cmap co wcel cc0 cG cfv cc0 wceq cA cc cG cdv co cdm
      wss wa wph cG cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr
      cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab wcel cG cc0 c1 cabs
      cmin ccom cbl cfv co cA cmap co wcel cc0 cG cfv cc0 wceq cA cc cG cdv co
      cdm wss wa wa rmaned.2 cA cG vr rmexnormel sylib simpld elmaprd cc0 c1
      cabs cmin ccom cbl cfv co cc wss wph rmdkbss a1i fssd ffvelcdmda subcld
      wph cT crp wcel va cv cA wcel rmaned.3 adantr rmanesc fmpttd $.
  $( The rescaled difference is holomorphic on the full domain. $)
  rmanehol $p |- ( ph -> A C_ dom ( CC _D ( a e. A |-> ( ( 1 / T ) x. ( ( F `
    a ) - ( G ` a ) ) ) ) ) ) $=
    wph cA cA cc va cA c1 cT cdiv co va cv cF cfv va cv cG cfv cmin co cmul co
      cmpt cdv co cdm cA ssid wph cc va cA c1 cT cdiv co va cv cF cfv va cv cG
      cfv cmin co cmul co cmpt cdv co cdm va cA c1 cT cdiv co va cv cc cF cdv
      co cfv va cv cc cG cdv co cfv cmin co cmul co cmpt cdm cA wph cc va cA
      c1 cT cdiv co va cv cF cfv va cv cG cfv cmin co cmul co cmpt cdv co va
      cA c1 cT cdiv co va cv cc cF cdv co cfv va cv cc cG cdv co cfv cmin co
      cmul co cmpt wph cA cT cF cG vr va rmaned.1 rmaned.2 rmaned.3 rmanedv
      dmeqd wph va va cA c1 cT cdiv co va cv cc cF cdv co cfv va cv cc cG cdv
      co cfv cmin co cmul co cmpt cA c1 cT cdiv co va cv cc cF cdv co cfv va
      cv cc cG cdv co cfv cmin co cmul co cc va cA c1 cT cdiv co va cv cc cF
      cdv co cfv va cv cc cG cdv co cfv cmin co cmul co cmpt eqid wph va cv cA
      wcel wa cT va cv cc cF cdv co cfv va cv cc cG cdv co cfv cmin co wph va
      cv cA wcel wa va cv cc cF cdv co cfv va cv cc cG cdv co cfv wph cA cc va
      cv cc cF cdv co wph cA cF vr rmaned.1 rmanedc ffvelcdmda wph cA cc va cv
      cc cG cdv co wph cA cG vr rmaned.2 rmanedc ffvelcdmda subcld wph cT crp
      wcel va cv cA wcel rmaned.3 adantr rmanesc dmmptd eqtrd sseqtrrid $.
  rmaned.z $e |- ( ph -> Z e. A ) $.
  $( Evaluate the rescaled difference. $)
  rmaneval $p |- ( ph -> ( ( a e. A |-> ( ( 1 / T ) x. ( ( F ` a ) - ( G ` a )
    ) ) ) ` Z ) = ( ( 1 / T ) x. ( ( F ` Z ) - ( G ` Z ) ) ) ) $=
    wph va cZ c1 cT cdiv co va cv cF cfv va cv cG cfv cmin co cmul co c1 cT
      cdiv co cZ cF cfv cZ cG cfv cmin co cmul co cA va cA c1 cT cdiv co va cv
      cF cfv va cv cG cfv cmin co cmul co cmpt cc va cA c1 cT cdiv co va cv cF
      cfv va cv cG cfv cmin co cmul co cmpt eqid va cv cZ wceq va cv cF cfv va
      cv cG cfv cmin co cZ cF cfv cZ cG cfv cmin co c1 cT cdiv co cmul va cv
      cZ wceq va cv cF cfv cZ cF cfv va cv cG cfv cZ cG cfv cmin va cv cZ cF
      fveq2 va cv cZ cG fveq2 oveq12d oveq2d rmaned.z wph cT cZ cF cfv cZ cG
      cfv cmin co wph cZ cF cfv cZ cG cfv wph cA cc cZ cF wph cA cc0 c1 cabs
      cmin ccom cbl cfv co cc cF wph cA cc0 c1 cabs cmin ccom cbl cfv co cF
      wph cF cc0 c1 cabs cmin ccom cbl cfv co cA cmap co wcel cc0 cF cfv cc0
      wceq cA cc cF cdv co cdm wss wa wph cF cc0 vr cv cfv cc0 wceq cA cc vr
      cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab
      wcel cF cc0 c1 cabs cmin ccom cbl cfv co cA cmap co wcel cc0 cF cfv cc0
      wceq cA cc cF cdv co cdm wss wa wa rmaned.1 cA cF vr rmexnormel sylib
      simpld elmaprd cc0 c1 cabs cmin ccom cbl cfv co cc wss wph rmdkbss a1i
      fssd rmaned.z ffvelcdmd wph cA cc cZ cG wph cA cc0 c1 cabs cmin ccom cbl
      cfv co cc cG wph cA cc0 c1 cabs cmin ccom cbl cfv co cG wph cG cc0 c1
      cabs cmin ccom cbl cfv co cA cmap co wcel cc0 cG cfv cc0 wceq cA cc cG
      cdv co cdm wss wa wph cG cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm
      wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab wcel cG cc0
      c1 cabs cmin ccom cbl cfv co cA cmap co wcel cc0 cG cfv cc0 wceq cA cc
      cG cdv co cdm wss wa wa rmaned.2 cA cG vr rmexnormel sylib simpld
      elmaprd cc0 c1 cabs cmin ccom cbl cfv co cc wss wph rmdkbss a1i fssd
      rmaned.z ffvelcdmd subcld rmaned.3 rmanesc fvmptd3 $.
  $( Evaluate the derivative of the rescaled difference. $)
  rmanedval $p |- ( ph -> ( ( CC _D ( a e. A |-> ( ( 1 / T ) x. ( ( F ` a ) -
    ( G ` a ) ) ) ) ) ` Z ) = ( ( 1 / T ) x. ( ( ( CC _D F ) ` Z ) - ( ( CC _D
    G ) ` Z ) ) ) ) $=
    wph cZ cc va cA c1 cT cdiv co va cv cF cfv va cv cG cfv cmin co cmul co
      cmpt cdv co cfv cZ va cA c1 cT cdiv co va cv cc cF cdv co cfv va cv cc
      cG cdv co cfv cmin co cmul co cmpt cfv c1 cT cdiv co cZ cc cF cdv co cfv
      cZ cc cG cdv co cfv cmin co cmul co wph cZ cc va cA c1 cT cdiv co va cv
      cF cfv va cv cG cfv cmin co cmul co cmpt cdv co va cA c1 cT cdiv co va
      cv cc cF cdv co cfv va cv cc cG cdv co cfv cmin co cmul co cmpt wph cA
      cT cF cG vr va rmaned.1 rmaned.2 rmaned.3 rmanedv fveq1d wph va cZ c1 cT
      cdiv co va cv cc cF cdv co cfv va cv cc cG cdv co cfv cmin co cmul co c1
      cT cdiv co cZ cc cF cdv co cfv cZ cc cG cdv co cfv cmin co cmul co cA va
      cA c1 cT cdiv co va cv cc cF cdv co cfv va cv cc cG cdv co cfv cmin co
      cmul co cmpt cc va cA c1 cT cdiv co va cv cc cF cdv co cfv va cv cc cG
      cdv co cfv cmin co cmul co cmpt eqid va cv cZ wceq va cv cc cF cdv co
      cfv va cv cc cG cdv co cfv cmin co cZ cc cF cdv co cfv cZ cc cG cdv co
      cfv cmin co c1 cT cdiv co cmul va cv cZ wceq va cv cc cF cdv co cfv cZ
      cc cF cdv co cfv va cv cc cG cdv co cfv cZ cc cG cdv co cfv cmin va cv
      cZ cc cF cdv co fveq2 va cv cZ cc cG cdv co fveq2 oveq12d oveq2d
      rmaned.z wph cT cZ cc cF cdv co cfv cZ cc cG cdv co cfv cmin co wph cZ
      cc cF cdv co cfv cZ cc cG cdv co cfv wph cA cc cZ cc cF cdv co wph cA cF
      vr rmaned.1 rmanedc rmaned.z ffvelcdmd wph cA cc cZ cc cG cdv co wph cA
      cG vr rmaned.2 rmanedc rmaned.z ffvelcdmd subcld rmaned.3 rmanesc
      fvmptd3 eqtrd $.
$}

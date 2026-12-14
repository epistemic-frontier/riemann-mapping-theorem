${
  rmscrlt.1 $e |- ( ph -> R e. RR ) $.
  rmscrlt.2 $e |- ( ph -> L e. RR ) $.
  rmscrlt.3 $e |- ( ph -> 1 < L ) $.
  $( Strict version of the inner radius criterion. $)
  rmscrlt $p |- ( ph -> ( R < ( ( L - 1 ) / ( L + 1 ) ) <-> ( 1 + R ) < ( L x.
    ( 1 - R ) ) ) ) $=
    wph cR cL c1 cmin co cL c1 caddc co cdiv co clt wbr c1 cR caddc co cL cL
      cR cmul co cmin co clt wbr c1 cR caddc co cL c1 cR cmin co cmul co clt
      wbr wph cR cL c1 cmin co cL c1 caddc co cdiv co clt wbr cL cR cmul co c1
      cR caddc co caddc co cL clt wbr c1 cR caddc co cL cL cR cmul co cmin co
      clt wbr wph cR cL c1 cmin co cL c1 caddc co cdiv co clt wbr c1 cL cR
      cmul co cR caddc co caddc co cL clt wbr cL cR cmul co c1 cR caddc co
      caddc co cL clt wbr wph cR cL c1 cmin co cL c1 caddc co cdiv co clt wbr
      cL cR cmul co cR caddc co cL c1 cmin co clt wbr c1 cL cR cmul co cR
      caddc co caddc co cL clt wbr wph cL c1 caddc co cR cmul co cL c1 cmin co
      clt wbr cR cL c1 cmin co cL c1 caddc co cdiv co clt wbr cL cR cmul co cR
      caddc co cL c1 cmin co clt wbr wph cR cL c1 cmin co cL c1 caddc co
      rmscrlt.1 wph cL c1 rmscrlt.2 wph 1red resubcld wph cL rmscrlt.2
      rmscrlt.3 rmscladd ltmuldiv2d wph cL c1 caddc co cR cmul co cL cR cmul
      co cR caddc co cL c1 cmin co clt wph cL cR wph cL rmscrlt.2 recnd wph cR
      rmscrlt.1 recnd adddirp1d breq1d bitr3d wph c1 cL cR cmul co cR caddc co
      cL wph 1red wph cL cR cmul co cR wph cL cR rmscrlt.2 rmscrlt.1 remulcld
      rmscrlt.1 readdcld rmscrlt.2 ltaddsub2d bitr4d wph c1 cL cR cmul co cR
      caddc co caddc co cL cR cmul co c1 cR caddc co caddc co cL clt wph c1 cL
      cR cmul co cR wph 1cnd wph cL cR wph cL rmscrlt.2 recnd wph cR rmscrlt.1
      recnd mulcld wph cR rmscrlt.1 recnd add12d breq1d bitrd wph cL cR cmul
      co c1 cR caddc co cL wph cL cR rmscrlt.2 rmscrlt.1 remulcld wph c1 cR
      wph 1red rmscrlt.1 readdcld rmscrlt.2 ltaddsub2d bitrd wph cL c1 cR cmin
      co cmul co cL cL cR cmul co cmin co c1 cR caddc co clt wph cL c1 cR cmin
      co cmul co cL c1 cmul co cL cR cmul co cmin co cL cL cR cmul co cmin co
      wph cL c1 cR wph cL rmscrlt.2 recnd wph 1cnd wph cR rmscrlt.1 recnd
      subdid wph cL c1 cmul co cL cL cR cmul co cmin wph cL wph cL rmscrlt.2
      recnd mulridd oveq1d eqtrd breq2d bitr4d $.
$}

${
  rmsclevel.1 $e |- ( ph -> N e. NN0 ) $.
  $( The levels are real, starting with level five. $)
  rmsclevel $p |- ( ph -> ( 5 x. ( 2 ^ N ) ) e. RR ) $=
    wph c5 c2 cN cexp co cmul co wph c5 c2 cN cexp co c5 cn wcel wph 5nn a1i
      wph c2 cN c2 cn wcel wph 2nn a1i rmsclevel.1 nnexpcld nnmulcld nnred $.
$}

${
  rmsclevelg.1 $e |- ( ph -> N e. NN0 ) $.
  $( Every dyadic level is strictly greater than one. $)
  rmsclevelg $p |- ( ph -> 1 < ( 5 x. ( 2 ^ N ) ) ) $=
    wph c1 c5 c5 c2 cN cexp co cmul co wph 1red c5 cr wcel wph 5re a1i wph cN
      rmsclevelg.1 rmsclevel c1 c5 clt wbr wph 1lt5 a1i wph c5 c2 cN cexp co
      c5 cr wcel wph 5re a1i wph c2 cN cexp co wph c2 cN c2 cn wcel wph 2nn
      a1i rmsclevelg.1 nnexpcld nnred wph c5 c5 crp wcel wph 5rp a1i rpge0d
      wph c2 cN cexp co wph c2 cN c2 cn wcel wph 2nn a1i rmsclevelg.1 nnexpcld
      nnge1d lemulge11d ltletrd $.
$}

${
  rmscdyr.1 $e |- ( ph -> R e. RR ) $.
  rmscdyr.2 $e |- ( ph -> R < 1 ) $.
  rmscdyr.3 $e |- ( ph -> N e. NN0 ) $.
  rmscdyr.4 $e |- ( ph -> ( ( 1 + R ) / ( 1 - R ) ) < ( 2 ^ N ) ) $.
  $( A power of two above the radial threshold suffices for strict containment
    at that level. $)
  rmscdyr $p |- ( ph -> R < ( ( ( 5 x. ( 2 ^ N ) ) - 1 ) / ( ( 5 x. ( 2 ^ N )
    ) + 1 ) ) ) $=
    wph cR c5 c2 cN cexp co cmul co c1 cmin co c5 c2 cN cexp co cmul co c1
      caddc co cdiv co clt wbr c1 cR caddc co c5 c2 cN cexp co cmul co c1 cR
      cmin co cmul co clt wbr wph c1 cR caddc co c1 cR cmin co cdiv co c5 c2
      cN cexp co cmul co clt wbr c1 cR caddc co c5 c2 cN cexp co cmul co c1 cR
      cmin co cmul co clt wbr wph c1 cR caddc co c1 cR cmin co cdiv co c2 cN
      cexp co c5 c2 cN cexp co cmul co wph c1 cR caddc co c1 cR cmin co wph c1
      cR wph 1red rmscdyr.1 readdcld wph c1 cR cmin co wph c1 cR wph 1red
      rmscdyr.1 resubcld wph cR c1 clt wbr cc0 c1 cR cmin co clt wbr rmscdyr.2
      wph cR c1 rmscdyr.1 wph 1red posdifd mpbid elrpd rerpdivcld wph c2 cN
      cexp co wph c2 cN c2 cn wcel wph 2nn a1i rmscdyr.3 nnexpcld nnred wph cN
      rmscdyr.3 rmsclevel rmscdyr.4 wph c2 cN cexp co c5 wph c2 cN cexp co wph
      c2 cN c2 cn wcel wph 2nn a1i rmscdyr.3 nnexpcld nnred c5 cr wcel wph 5re
      a1i wph c2 cN cexp co wph c2 cN cexp co wph c2 cN c2 cn wcel wph 2nn a1i
      rmscdyr.3 nnexpcld nnrpd rpge0d wph c5 c5 cn wcel wph 5nn a1i nnge1d
      lemulge12d ltletrd wph c1 cR caddc co c5 c2 cN cexp co cmul co c1 cR
      cmin co wph c1 cR wph 1red rmscdyr.1 readdcld wph cN rmscdyr.3 rmsclevel
      wph c1 cR cmin co wph c1 cR wph 1red rmscdyr.1 resubcld wph cR c1 clt
      wbr cc0 c1 cR cmin co clt wbr rmscdyr.2 wph cR c1 rmscdyr.1 wph 1red
      posdifd mpbid elrpd ltdivmul2d mpbid wph cR c5 c2 cN cexp co cmul co
      rmscdyr.1 wph cN rmscdyr.3 rmsclevel wph cN rmscdyr.3 rmsclevelg rmscrlt
      mpbird $.
$}

${
  rmscdyup.1 $e |- ( ph -> R e. RR ) $.
  rmscdyup.2 $e |- ( ph -> R < 1 ) $.
  rmscdyup.3 $e |- ( ph -> K e. NN ) $.
  rmscdyup.4 $e |- ( ph -> N e. NN ) $.
  rmscdyup.5 $e |- ( ph -> ( ( 1 + R ) / ( 1 - R ) ) < ( 2 ^ K ) ) $.
  rmscdyup.6 $e |- ( ph -> K <_ N ) $.
  $( All subsequent levels retain strict containment. $)
  rmscdyup $p |- ( ph -> R < ( ( ( 5 x. ( 2 ^ N ) ) - 1 ) / ( ( 5 x. ( 2 ^ N )
    ) + 1 ) ) ) $=
    wph cR cN rmscdyup.1 rmscdyup.2 wph cN rmscdyup.4 nnnn0d wph c1 cR caddc
      co c1 cR cmin co cdiv co c2 cK cexp co c2 cN cexp co wph c1 cR caddc co
      c1 cR cmin co wph c1 cR wph 1red rmscdyup.1 readdcld wph c1 cR cmin co
      wph c1 cR wph 1red rmscdyup.1 resubcld wph cR c1 clt wbr cc0 c1 cR cmin
      co clt wbr rmscdyup.2 wph cR c1 rmscdyup.1 wph 1red posdifd mpbid elrpd
      rerpdivcld wph c2 cK c2 cr wcel wph 2re a1i wph cK rmscdyup.3 nnnn0d
      reexpcld wph c2 cN c2 cr wcel wph 2re a1i wph cN rmscdyup.4 nnnn0d
      reexpcld rmscdyup.5 wph cK cN cle wbr c2 cK cexp co c2 cN cexp co cle
      wbr rmscdyup.6 wph c2 cK cN c2 cr wcel wph 2re a1i wph cK rmscdyup.3
      nnzd wph cN rmscdyup.4 nnzd c1 c2 clt wbr wph 1lt2 a1i leexp2d mpbid
      ltletrd rmscdyr $.
$}

${
  $d k R $.
  $d k ph $.
  rmscex.1 $e |- ( ph -> R e. RR ) $.
  rmscex.2 $e |- ( ph -> R < 1 ) $.
  $( Every real radius below one lies strictly inside the inner radius at some
    dyadic level. $)
  rmscex $p |- ( ph -> E. k e. NN R < ( ( ( 5 x. ( 2 ^ k ) ) - 1 ) / ( ( 5 x.
    ( 2 ^ k ) ) + 1 ) ) ) $=
    wph c1 cR caddc co c1 cR cmin co cdiv co c2 vk cv cexp co clt wbr vk cn
      wrex cR c5 c2 vk cv cexp co cmul co c1 cmin co c5 c2 vk cv cexp co cmul
      co c1 caddc co cdiv co clt wbr vk cn wrex wph c1 cR caddc co c1 cR cmin
      co cdiv co cr wcel c2 cr wcel c1 c2 clt wbr c1 cR caddc co c1 cR cmin co
      cdiv co c2 vk cv cexp co clt wbr vk cn wrex wph c1 cR caddc co c1 cR
      cmin co wph c1 cR wph 1red rmscex.1 readdcld wph c1 cR cmin co wph c1 cR
      wph 1red rmscex.1 resubcld wph cR c1 clt wbr cc0 c1 cR cmin co clt wbr
      rmscex.2 wph cR c1 rmscex.1 wph 1red posdifd mpbid elrpd rerpdivcld c2
      cr wcel wph 2re a1i c1 c2 clt wbr wph 1lt2 a1i c1 cR caddc co c1 cR cmin
      co cdiv co c2 vk expnbnd syl3anc wph c1 cR caddc co c1 cR cmin co cdiv
      co c2 vk cv cexp co clt wbr cR c5 c2 vk cv cexp co cmul co c1 cmin co c5
      c2 vk cv cexp co cmul co c1 caddc co cdiv co clt wbr vk cn wph vk cv cn
      wcel wa c1 cR caddc co c1 cR cmin co cdiv co c2 vk cv cexp co clt wbr cR
      c5 c2 vk cv cexp co cmul co c1 cmin co c5 c2 vk cv cexp co cmul co c1
      caddc co cdiv co clt wbr wph vk cv cn wcel wa c1 cR caddc co c1 cR cmin
      co cdiv co c2 vk cv cexp co clt wbr wa cR vk cv wph vk cv cn wcel wa cR
      cr wcel c1 cR caddc co c1 cR cmin co cdiv co c2 vk cv cexp co clt wbr
      wph cR cr wcel vk cv cn wcel rmscex.1 adantr adantr wph vk cv cn wcel wa
      cR c1 clt wbr c1 cR caddc co c1 cR cmin co cdiv co c2 vk cv cexp co clt
      wbr wph cR c1 clt wbr vk cv cn wcel rmscex.2 adantr adantr wph vk cv cn
      wcel wa c1 cR caddc co c1 cR cmin co cdiv co c2 vk cv cexp co clt wbr wa
      vk cv wph vk cv cn wcel wa vk cv cn wcel c1 cR caddc co c1 cR cmin co
      cdiv co c2 vk cv cexp co clt wbr wph vk cv cn wcel simpr adantr nnnn0d
      wph vk cv cn wcel wa c1 cR caddc co c1 cR cmin co cdiv co c2 vk cv cexp
      co clt wbr simpr rmscdyr ex reximdva mpd $.
$}

${
  $d k R $.
  $d k ph $.
  $d n R $.
  $d n ph $.
  $d k n $.
  rmsctail.1 $e |- ( ph -> R e. RR ) $.
  rmsctail.2 $e |- ( ph -> R < 1 ) $.
  $( Dyadic exhaustion in eventual form. From some index onwards all inner
    radii exceed the prescribed radius. $)
  rmsctail $p |- ( ph -> E. k e. NN A. n e. NN ( k <_ n -> R < ( ( ( 5 x. ( 2
    ^ n ) ) - 1 ) / ( ( 5 x. ( 2 ^ n ) ) + 1 ) ) ) ) $=
    wph c1 cR caddc co c1 cR cmin co cdiv co c2 vk cv cexp co clt wbr vk cn
      wrex vk cv vn cv cle wbr cR c5 c2 vn cv cexp co cmul co c1 cmin co c5 c2
      vn cv cexp co cmul co c1 caddc co cdiv co clt wbr wi vn cn wral vk cn
      wrex wph c1 cR caddc co c1 cR cmin co cdiv co cr wcel c2 cr wcel c1 c2
      clt wbr c1 cR caddc co c1 cR cmin co cdiv co c2 vk cv cexp co clt wbr vk
      cn wrex wph c1 cR caddc co c1 cR cmin co wph c1 cR wph 1red rmsctail.1
      readdcld wph c1 cR cmin co wph c1 cR wph 1red rmsctail.1 resubcld wph cR
      c1 clt wbr cc0 c1 cR cmin co clt wbr rmsctail.2 wph cR c1 rmsctail.1 wph
      1red posdifd mpbid elrpd rerpdivcld c2 cr wcel wph 2re a1i c1 c2 clt wbr
      wph 1lt2 a1i c1 cR caddc co c1 cR cmin co cdiv co c2 vk expnbnd syl3anc
      wph c1 cR caddc co c1 cR cmin co cdiv co c2 vk cv cexp co clt wbr vk cv
      vn cv cle wbr cR c5 c2 vn cv cexp co cmul co c1 cmin co c5 c2 vn cv cexp
      co cmul co c1 caddc co cdiv co clt wbr wi vn cn wral vk cn wph vk cv cn
      wcel wa c1 cR caddc co c1 cR cmin co cdiv co c2 vk cv cexp co clt wbr vk
      cv vn cv cle wbr cR c5 c2 vn cv cexp co cmul co c1 cmin co c5 c2 vn cv
      cexp co cmul co c1 caddc co cdiv co clt wbr wi vn cn wral wph vk cv cn
      wcel wa c1 cR caddc co c1 cR cmin co cdiv co c2 vk cv cexp co clt wbr wa
      vk cv vn cv cle wbr cR c5 c2 vn cv cexp co cmul co c1 cmin co c5 c2 vn
      cv cexp co cmul co c1 caddc co cdiv co clt wbr wi vn cn wph vk cv cn
      wcel wa c1 cR caddc co c1 cR cmin co cdiv co c2 vk cv cexp co clt wbr wa
      vn cv cn wcel wa vk cv vn cv cle wbr cR c5 c2 vn cv cexp co cmul co c1
      cmin co c5 c2 vn cv cexp co cmul co c1 caddc co cdiv co clt wbr wph vk
      cv cn wcel wa c1 cR caddc co c1 cR cmin co cdiv co c2 vk cv cexp co clt
      wbr wa vn cv cn wcel wa vk cv vn cv cle wbr wa cR vk cv vn cv wph vk cv
      cn wcel wa c1 cR caddc co c1 cR cmin co cdiv co c2 vk cv cexp co clt wbr
      wa vn cv cn wcel wa cR cr wcel vk cv vn cv cle wbr wph vk cv cn wcel wa
      c1 cR caddc co c1 cR cmin co cdiv co c2 vk cv cexp co clt wbr wa cR cr
      wcel vn cv cn wcel wph vk cv cn wcel wa cR cr wcel c1 cR caddc co c1 cR
      cmin co cdiv co c2 vk cv cexp co clt wbr wph cR cr wcel vk cv cn wcel
      rmsctail.1 adantr adantr adantr adantr wph vk cv cn wcel wa c1 cR caddc
      co c1 cR cmin co cdiv co c2 vk cv cexp co clt wbr wa vn cv cn wcel wa cR
      c1 clt wbr vk cv vn cv cle wbr wph vk cv cn wcel wa c1 cR caddc co c1 cR
      cmin co cdiv co c2 vk cv cexp co clt wbr wa cR c1 clt wbr vn cv cn wcel
      wph vk cv cn wcel wa cR c1 clt wbr c1 cR caddc co c1 cR cmin co cdiv co
      c2 vk cv cexp co clt wbr wph cR c1 clt wbr vk cv cn wcel rmsctail.2
      adantr adantr adantr adantr wph vk cv cn wcel wa c1 cR caddc co c1 cR
      cmin co cdiv co c2 vk cv cexp co clt wbr wa vn cv cn wcel wa vk cv cn
      wcel vk cv vn cv cle wbr wph vk cv cn wcel wa c1 cR caddc co c1 cR cmin
      co cdiv co c2 vk cv cexp co clt wbr wa vk cv cn wcel vn cv cn wcel wph
      vk cv cn wcel wa vk cv cn wcel c1 cR caddc co c1 cR cmin co cdiv co c2
      vk cv cexp co clt wbr wph vk cv cn wcel simpr adantr adantr adantr wph
      vk cv cn wcel wa c1 cR caddc co c1 cR cmin co cdiv co c2 vk cv cexp co
      clt wbr wa vn cv cn wcel wa vn cv cn wcel vk cv vn cv cle wbr wph vk cv
      cn wcel wa c1 cR caddc co c1 cR cmin co cdiv co c2 vk cv cexp co clt wbr
      wa vn cv cn wcel simpr adantr wph vk cv cn wcel wa c1 cR caddc co c1 cR
      cmin co cdiv co c2 vk cv cexp co clt wbr wa vn cv cn wcel wa c1 cR caddc
      co c1 cR cmin co cdiv co c2 vk cv cexp co clt wbr vk cv vn cv cle wbr
      wph vk cv cn wcel wa c1 cR caddc co c1 cR cmin co cdiv co c2 vk cv cexp
      co clt wbr wa c1 cR caddc co c1 cR cmin co cdiv co c2 vk cv cexp co clt
      wbr vn cv cn wcel wph vk cv cn wcel wa c1 cR caddc co c1 cR cmin co cdiv
      co c2 vk cv cexp co clt wbr simpr adantr adantr wph vk cv cn wcel wa c1
      cR caddc co c1 cR cmin co cdiv co c2 vk cv cexp co clt wbr wa vn cv cn
      wcel wa vk cv vn cv cle wbr simpr rmscdyup ex ralrimiva ex reximdva mpd
      $.
$}

${
  rmscltprod.1 $e |- ( ph -> R e. RR ) $.
  rmscltprod.2 $e |- ( ph -> 0 <_ R ) $.
  rmscltprod.3 $e |- ( ph -> L e. RR ) $.
  $( Strict comparison after multiplying by the positive factor one plus the
    radius. $)
  rmscltprod $p |- ( ph -> ( ( 1 + R ) < ( L x. ( 1 - R ) ) <-> ( ( 1 + R ) ^
    2 ) < ( L x. ( 1 - ( R ^ 2 ) ) ) ) ) $=
    wph c1 cR caddc co cL c1 cR cmin co cmul co clt wbr c1 cR caddc co c1 cR
      caddc co cmul co c1 cR caddc co cL c1 cR cmin co cmul co cmul co clt wbr
      c1 cR caddc co c2 cexp co cL c1 cR c2 cexp co cmin co cmul co clt wbr
      wph c1 cR caddc co cL c1 cR cmin co cmul co c1 cR caddc co wph c1 cR wph
      1red rmscltprod.1 readdcld wph cL c1 cR cmin co rmscltprod.3 wph c1 cR
      wph 1red rmscltprod.1 resubcld remulcld wph c1 cR caddc co wph c1 cR wph
      1red rmscltprod.1 readdcld wph c1 cR wph 1red rmscltprod.1 cc0 c1 clt
      wbr wph 0lt1 a1i rmscltprod.2 addgtge0d elrpd ltmul2d wph c1 cR caddc co
      c1 cR caddc co cmul co c1 cR caddc co c2 cexp co c1 cR caddc co cL c1 cR
      cmin co cmul co cmul co cL c1 cR c2 cexp co cmin co cmul co clt wph c1
      cR caddc co c2 cexp co c1 cR caddc co c1 cR caddc co cmul co wph c1 cR
      caddc co wph c1 cR wph 1cnd wph cR rmscltprod.1 recnd addcld sqvald
      eqcomd wph c1 cR caddc co cL c1 cR cmin co cmul co cmul co cL c1 cR
      caddc co c1 cR cmin co cmul co cmul co cL c1 cR c2 cexp co cmin co cmul
      co wph c1 cR caddc co cL c1 cR cmin co wph c1 cR wph 1cnd wph cR
      rmscltprod.1 recnd addcld wph cL rmscltprod.3 recnd wph c1 cR wph 1cnd
      wph cR rmscltprod.1 recnd subcld mul12d wph c1 cR caddc co c1 cR cmin co
      cmul co c1 cR c2 cexp co cmin co cL cmul wph cR wph cR rmscltprod.1
      recnd rmscfactor oveq2d eqtrd breq12d bitrd $.
$}

${
  rmscanlt.1 $e |- ( ph -> Z e. CC ) $.
  rmscanlt.2 $e |- ( ph -> U e. CC ) $.
  rmscanlt.3 $e |- ( ph -> ( abs ` U ) = 1 ) $.
  rmscanlt.4 $e |- ( ph -> L e. RR ) $.
  rmscanlt.5 $e |- ( ph -> 1 < L ) $.
  rmscanlt.6 $e |- ( ph -> ( abs ` Z ) < ( ( L - 1 ) / ( L + 1 ) ) ) $.
  $( Strict inner disk bound in every direction. $)
  rmscanlt $p |- ( ph -> ( ( ( abs ` ( U - Z ) ) ^ 2 ) / ( 1 - ( ( abs ` Z ) ^
    2 ) ) ) < L ) $=
    wph cU cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co
      cdiv co cL clt wbr cU cZ cmin co cabs cfv c2 cexp co cL c1 cZ cabs cfv
      c2 cexp co cmin co cmul co clt wbr wph cU cZ cmin co cabs cfv c2 cexp co
      c1 cZ cabs cfv caddc co c2 cexp co cL c1 cZ cabs cfv c2 cexp co cmin co
      cmul co wph cU cZ cmin co cabs cfv wph cU cZ cmin co wph cU cZ
      rmscanlt.2 rmscanlt.1 subcld abscld resqcld wph c1 cZ cabs cfv caddc co
      wph c1 cZ cabs cfv wph 1red wph cZ rmscanlt.1 abscld readdcld resqcld
      wph cL c1 cZ cabs cfv c2 cexp co cmin co rmscanlt.4 wph c1 cZ cabs cfv
      c2 cexp co wph 1red wph cZ cabs cfv wph cZ rmscanlt.1 abscld resqcld
      resubcld remulcld wph cU cZ rmscanlt.1 rmscanlt.2 rmscanlt.3 rmsctri wph
      c1 cZ cabs cfv caddc co cL c1 cZ cabs cfv cmin co cmul co clt wbr c1 cZ
      cabs cfv caddc co c2 cexp co cL c1 cZ cabs cfv c2 cexp co cmin co cmul
      co clt wbr wph cZ cabs cfv cL c1 cmin co cL c1 caddc co cdiv co clt wbr
      c1 cZ cabs cfv caddc co cL c1 cZ cabs cfv cmin co cmul co clt wbr
      rmscanlt.6 wph cZ cabs cfv cL wph cZ rmscanlt.1 abscld rmscanlt.4
      rmscanlt.5 rmscrlt mpbid wph cZ cabs cfv cL wph cZ rmscanlt.1 abscld wph
      cZ rmscanlt.1 absge0d rmscanlt.4 rmscltprod mpbid lelttrd wph cU cZ cmin
      co cabs cfv c2 cexp co cL c1 cZ cabs cfv c2 cexp co cmin co wph cU cZ
      cmin co cabs cfv wph cU cZ cmin co wph cU cZ rmscanlt.2 rmscanlt.1
      subcld abscld resqcld rmscanlt.4 wph cZ cabs cfv wph cZ rmscanlt.1
      abscld wph cZ rmscanlt.1 absge0d wph cZ cabs cfv cL c1 cmin co cL c1
      caddc co cdiv co c1 wph cZ rmscanlt.1 abscld wph cL c1 cmin co cL c1
      caddc co cdiv co wph cL rmscanlt.4 rmscanlt.5 rmscrhop rpred wph 1red
      rmscanlt.6 wph cL rmscanlt.4 rmscanlt.5 rmscrhol lttrd rmscden
      ltdivmul2d mpbird $.
$}

${
  rmscbound.1 $e |- ( ph -> Z e. CC ) $.
  rmscbound.2 $e |- ( ph -> U e. CC ) $.
  rmscbound.3 $e |- ( ph -> ( abs ` U ) = 1 ) $.
  rmscbound.4 $e |- ( ph -> R e. RR ) $.
  rmscbound.5 $e |- ( ph -> L e. RR ) $.
  rmscbound.6 $e |- ( ph -> 1 < L ) $.
  rmscbound.7 $e |- ( ph -> ( abs ` Z ) <_ R ) $.
  rmscbound.8 $e |- ( ph -> R < ( ( L - 1 ) / ( L + 1 ) ) ) $.
  $( A strict bound for the radius bounds the readings on the entire closed
    disk. $)
  rmscbound $p |- ( ph -> ( ( ( abs ` ( U - Z ) ) ^ 2 ) / ( 1 - ( ( abs ` Z )
    ^ 2 ) ) ) < L ) $=
    wph cU cL cZ rmscbound.1 rmscbound.2 rmscbound.3 rmscbound.5 rmscbound.6
      wph cZ cabs cfv cR cL c1 cmin co cL c1 caddc co cdiv co wph cZ
      rmscbound.1 abscld rmscbound.4 wph cL c1 cmin co cL c1 caddc co cdiv co
      wph cL rmscbound.5 rmscbound.6 rmscrhop rpred rmscbound.7 rmscbound.8
      lelttrd rmscanlt $.
$}

${
  $d u z $.
  $d u ph $.
  $d z ph $.
  $d u L $.
  $d z L $.
  $d u R $.
  $d z R $.
  rmscall.1 $e |- ( ph -> R e. RR ) $.
  rmscall.2 $e |- ( ph -> L e. RR ) $.
  rmscall.3 $e |- ( ph -> 1 < L ) $.
  rmscall.4 $e |- ( ph -> R < ( ( L - 1 ) / ( L + 1 ) ) ) $.
  $( Uniform form of the scan estimate over all points of a closed disk and
    all unit directions at a fixed level. $)
  rmscall $p |- ( ph -> A. z e. CC A. u e. CC ( ( ( abs ` z ) <_ R /\ ( abs `
    u ) = 1 ) -> ( ( ( abs ` ( u - z ) ) ^ 2 ) / ( 1 - ( ( abs ` z ) ^ 2 ) ) )
    < L ) ) $=
    wph vz cv cabs cfv cR cle wbr vu cv cabs cfv c1 wceq wa vu cv vz cv cmin
      co cabs cfv c2 cexp co c1 vz cv cabs cfv c2 cexp co cmin co cdiv co cL
      clt wbr wi vu cc wral vz cc wph vz cv cc wcel wa vz cv cabs cfv cR cle
      wbr vu cv cabs cfv c1 wceq wa vu cv vz cv cmin co cabs cfv c2 cexp co c1
      vz cv cabs cfv c2 cexp co cmin co cdiv co cL clt wbr wi vu cc wph vz cv
      cc wcel wa vu cv cc wcel wa vz cv cabs cfv cR cle wbr vu cv cabs cfv c1
      wceq wa vu cv vz cv cmin co cabs cfv c2 cexp co c1 vz cv cabs cfv c2
      cexp co cmin co cdiv co cL clt wbr wph vz cv cc wcel wa vu cv cc wcel wa
      vz cv cabs cfv cR cle wbr vu cv cabs cfv c1 wceq wa wa cR vu cv cL vz cv
      wph vz cv cc wcel wa vu cv cc wcel wa vz cv cc wcel vz cv cabs cfv cR
      cle wbr vu cv cabs cfv c1 wceq wa wph vz cv cc wcel wa vz cv cc wcel vu
      cv cc wcel wph vz cv cc wcel simpr adantr adantr wph vz cv cc wcel wa vu
      cv cc wcel wa vu cv cc wcel vz cv cabs cfv cR cle wbr vu cv cabs cfv c1
      wceq wa wph vz cv cc wcel wa vu cv cc wcel simpr adantr wph vz cv cc
      wcel wa vu cv cc wcel wa vz cv cabs cfv cR cle wbr vu cv cabs cfv c1
      wceq simprr wph vz cv cc wcel wa vu cv cc wcel wa cR cr wcel vz cv cabs
      cfv cR cle wbr vu cv cabs cfv c1 wceq wa wph vz cv cc wcel wa cR cr wcel
      vu cv cc wcel wph cR cr wcel vz cv cc wcel rmscall.1 adantr adantr
      adantr wph vz cv cc wcel wa vu cv cc wcel wa cL cr wcel vz cv cabs cfv
      cR cle wbr vu cv cabs cfv c1 wceq wa wph vz cv cc wcel wa cL cr wcel vu
      cv cc wcel wph cL cr wcel vz cv cc wcel rmscall.2 adantr adantr adantr
      wph vz cv cc wcel wa vu cv cc wcel wa c1 cL clt wbr vz cv cabs cfv cR
      cle wbr vu cv cabs cfv c1 wceq wa wph vz cv cc wcel wa c1 cL clt wbr vu
      cv cc wcel wph c1 cL clt wbr vz cv cc wcel rmscall.3 adantr adantr
      adantr wph vz cv cc wcel wa vu cv cc wcel wa vz cv cabs cfv cR cle wbr
      vu cv cabs cfv c1 wceq simprl wph vz cv cc wcel wa vu cv cc wcel wa cR
      cL c1 cmin co cL c1 caddc co cdiv co clt wbr vz cv cabs cfv cR cle wbr
      vu cv cabs cfv c1 wceq wa wph vz cv cc wcel wa cR cL c1 cmin co cL c1
      caddc co cdiv co clt wbr vu cv cc wcel wph cR cL c1 cmin co cL c1 caddc
      co cdiv co clt wbr vz cv cc wcel rmscall.4 adantr adantr adantr
      rmscbound ex ralrimiva ralrimiva $.
$}

${
  $d k n u z $.
  $d k R $.
  $d k ph $.
  $d n R $.
  $d n ph $.
  $d u ph $.
  $d z ph $.
  $d u R $.
  $d z R $.
  rmscexall.1 $e |- ( ph -> R e. RR ) $.
  rmscexall.2 $e |- ( ph -> R < 1 ) $.
  $( Uniform dyadic exhaustion. For every prescribed radius below one, from a
    single index onwards every point in the closed disk passes every unit
    direction strictly. $)
  rmscexall $p |- ( ph -> E. k e. NN A. n e. NN ( k <_ n -> A. z e. CC A. u e.
    CC ( ( ( abs ` z ) <_ R /\ ( abs ` u ) = 1 ) -> ( ( ( abs ` ( u - z ) ) ^
    2 ) / ( 1 - ( ( abs ` z ) ^ 2 ) ) ) < ( 5 x. ( 2 ^ n ) ) ) ) ) $=
    wph vk cv vn cv cle wbr cR c5 c2 vn cv cexp co cmul co c1 cmin co c5 c2 vn
      cv cexp co cmul co c1 caddc co cdiv co clt wbr wi vn cn wral vk cn wrex
      vk cv vn cv cle wbr vz cv cabs cfv cR cle wbr vu cv cabs cfv c1 wceq wa
      vu cv vz cv cmin co cabs cfv c2 cexp co c1 vz cv cabs cfv c2 cexp co
      cmin co cdiv co c5 c2 vn cv cexp co cmul co clt wbr wi vu cc wral vz cc
      wral wi vn cn wral vk cn wrex wph cR vk vn rmscexall.1 rmscexall.2
      rmsctail wph vk cv vn cv cle wbr cR c5 c2 vn cv cexp co cmul co c1 cmin
      co c5 c2 vn cv cexp co cmul co c1 caddc co cdiv co clt wbr wi vn cn wral
      vk cv vn cv cle wbr vz cv cabs cfv cR cle wbr vu cv cabs cfv c1 wceq wa
      vu cv vz cv cmin co cabs cfv c2 cexp co c1 vz cv cabs cfv c2 cexp co
      cmin co cdiv co c5 c2 vn cv cexp co cmul co clt wbr wi vu cc wral vz cc
      wral wi vn cn wral vk cn wph vk cv cn wcel wa vk cv vn cv cle wbr cR c5
      c2 vn cv cexp co cmul co c1 cmin co c5 c2 vn cv cexp co cmul co c1 caddc
      co cdiv co clt wbr wi vk cv vn cv cle wbr vz cv cabs cfv cR cle wbr vu
      cv cabs cfv c1 wceq wa vu cv vz cv cmin co cabs cfv c2 cexp co c1 vz cv
      cabs cfv c2 cexp co cmin co cdiv co c5 c2 vn cv cexp co cmul co clt wbr
      wi vu cc wral vz cc wral wi vn cn wph vk cv cn wcel wa vn cv cn wcel wa
      vk cv vn cv cle wbr cR c5 c2 vn cv cexp co cmul co c1 cmin co c5 c2 vn
      cv cexp co cmul co c1 caddc co cdiv co clt wbr wi vk cv vn cv cle wbr vz
      cv cabs cfv cR cle wbr vu cv cabs cfv c1 wceq wa vu cv vz cv cmin co
      cabs cfv c2 cexp co c1 vz cv cabs cfv c2 cexp co cmin co cdiv co c5 c2
      vn cv cexp co cmul co clt wbr wi vu cc wral vz cc wral wi wph vk cv cn
      wcel wa vn cv cn wcel wa vk cv vn cv cle wbr cR c5 c2 vn cv cexp co cmul
      co c1 cmin co c5 c2 vn cv cexp co cmul co c1 caddc co cdiv co clt wbr wi
      wa vk cv vn cv cle wbr vz cv cabs cfv cR cle wbr vu cv cabs cfv c1 wceq
      wa vu cv vz cv cmin co cabs cfv c2 cexp co c1 vz cv cabs cfv c2 cexp co
      cmin co cdiv co c5 c2 vn cv cexp co cmul co clt wbr wi vu cc wral vz cc
      wral wph vk cv cn wcel wa vn cv cn wcel wa vk cv vn cv cle wbr cR c5 c2
      vn cv cexp co cmul co c1 cmin co c5 c2 vn cv cexp co cmul co c1 caddc co
      cdiv co clt wbr wi wa vk cv vn cv cle wbr wa vz vu cR c5 c2 vn cv cexp
      co cmul co wph vk cv cn wcel wa vn cv cn wcel wa vk cv vn cv cle wbr cR
      c5 c2 vn cv cexp co cmul co c1 cmin co c5 c2 vn cv cexp co cmul co c1
      caddc co cdiv co clt wbr wi wa cR cr wcel vk cv vn cv cle wbr wph vk cv
      cn wcel wa vn cv cn wcel wa cR cr wcel vk cv vn cv cle wbr cR c5 c2 vn
      cv cexp co cmul co c1 cmin co c5 c2 vn cv cexp co cmul co c1 caddc co
      cdiv co clt wbr wi wph vk cv cn wcel wa cR cr wcel vn cv cn wcel wph cR
      cr wcel vk cv cn wcel rmscexall.1 adantr adantr adantr adantr wph vk cv
      cn wcel wa vn cv cn wcel wa vk cv vn cv cle wbr cR c5 c2 vn cv cexp co
      cmul co c1 cmin co c5 c2 vn cv cexp co cmul co c1 caddc co cdiv co clt
      wbr wi wa vk cv vn cv cle wbr wa vn cv wph vk cv cn wcel wa vn cv cn
      wcel wa vk cv vn cv cle wbr cR c5 c2 vn cv cexp co cmul co c1 cmin co c5
      c2 vn cv cexp co cmul co c1 caddc co cdiv co clt wbr wi wa vk cv vn cv
      cle wbr wa vn cv wph vk cv cn wcel wa vn cv cn wcel wa vk cv vn cv cle
      wbr cR c5 c2 vn cv cexp co cmul co c1 cmin co c5 c2 vn cv cexp co cmul
      co c1 caddc co cdiv co clt wbr wi wa vn cv cn wcel vk cv vn cv cle wbr
      wph vk cv cn wcel wa vn cv cn wcel wa vn cv cn wcel vk cv vn cv cle wbr
      cR c5 c2 vn cv cexp co cmul co c1 cmin co c5 c2 vn cv cexp co cmul co c1
      caddc co cdiv co clt wbr wi wph vk cv cn wcel wa vn cv cn wcel simpr
      adantr adantr nnnn0d rmsclevel wph vk cv cn wcel wa vn cv cn wcel wa vk
      cv vn cv cle wbr cR c5 c2 vn cv cexp co cmul co c1 cmin co c5 c2 vn cv
      cexp co cmul co c1 caddc co cdiv co clt wbr wi wa vk cv vn cv cle wbr wa
      vn cv wph vk cv cn wcel wa vn cv cn wcel wa vk cv vn cv cle wbr cR c5 c2
      vn cv cexp co cmul co c1 cmin co c5 c2 vn cv cexp co cmul co c1 caddc co
      cdiv co clt wbr wi wa vk cv vn cv cle wbr wa vn cv wph vk cv cn wcel wa
      vn cv cn wcel wa vk cv vn cv cle wbr cR c5 c2 vn cv cexp co cmul co c1
      cmin co c5 c2 vn cv cexp co cmul co c1 caddc co cdiv co clt wbr wi wa vn
      cv cn wcel vk cv vn cv cle wbr wph vk cv cn wcel wa vn cv cn wcel wa vn
      cv cn wcel vk cv vn cv cle wbr cR c5 c2 vn cv cexp co cmul co c1 cmin co
      c5 c2 vn cv cexp co cmul co c1 caddc co cdiv co clt wbr wi wph vk cv cn
      wcel wa vn cv cn wcel simpr adantr adantr nnnn0d rmsclevelg wph vk cv cn
      wcel wa vn cv cn wcel wa vk cv vn cv cle wbr cR c5 c2 vn cv cexp co cmul
      co c1 cmin co c5 c2 vn cv cexp co cmul co c1 caddc co cdiv co clt wbr wi
      wa vk cv vn cv cle wbr wa vk cv vn cv cle wbr cR c5 c2 vn cv cexp co
      cmul co c1 cmin co c5 c2 vn cv cexp co cmul co c1 caddc co cdiv co clt
      wbr wph vk cv cn wcel wa vn cv cn wcel wa vk cv vn cv cle wbr cR c5 c2
      vn cv cexp co cmul co c1 cmin co c5 c2 vn cv cexp co cmul co c1 caddc co
      cdiv co clt wbr wi wa vk cv vn cv cle wbr simpr wph vk cv cn wcel wa vn
      cv cn wcel wa vk cv vn cv cle wbr cR c5 c2 vn cv cexp co cmul co c1 cmin
      co c5 c2 vn cv cexp co cmul co c1 caddc co cdiv co clt wbr wi wa vk cv
      vn cv cle wbr cR c5 c2 vn cv cexp co cmul co c1 cmin co c5 c2 vn cv cexp
      co cmul co c1 caddc co cdiv co clt wbr wi vk cv vn cv cle wbr wph vk cv
      cn wcel wa vn cv cn wcel wa vk cv vn cv cle wbr cR c5 c2 vn cv cexp co
      cmul co c1 cmin co c5 c2 vn cv cexp co cmul co c1 caddc co cdiv co clt
      wbr wi simpr adantr mpd rmscall ex ex ralimdva reximdva mpd $.
$}

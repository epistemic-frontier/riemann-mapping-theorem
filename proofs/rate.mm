
${
  rmts267.1 $e |- ( ph -> A = ( B .|| C ) ) $.
  rmts267.2 $e |- ( ph -> B = D ) $.
  rmts267.3 $e |- ( ph -> C = ./ ) $.
  $( Shared derivation using eqtrd, oveq12d. $)
  rmts267 $p |- ( ph -> A = ( D .|| ./ ) ) $=
    wph cA cB cC c.pa co cD c.dv c.pa co rmts267.1 wph cB cD cC c.dv c.pa
      rmts267.2 rmts267.3 oveq12d eqtrd $.
$}

${
  rmut134.1 $e |- ( ph -> ch ) $.
  rmut134.2 $e |- ( ph -> th ) $.
  rmut134.3 $e |- ( th -> ( ps <-> ch ) ) $.
  $( Shared derivation using mpbird, syl. $)
  rmut134 $p |- ( ph -> ps ) $=
    wph wps wch rmut134.1 wph wth wps wch wb rmut134.2 rmut134.3 syl mpbird $.
$}

${
  rmctrl086.1 $e |- 2 e. RR+ $.
  rmctrl086.2 $e |- ( ph -> A e. RR+ ) $.
  $( Shared derivation using rpmulcld, a1i. $)
  rmctrl086 $p |- ( ph -> ( 2 x. A ) e. RR+ ) $=
    wph c2 cA c2 crp wcel wph rmctrl086.1 a1i rmctrl086.2 rpmulcld $.
$}
${
  rmrt.1 $e |- ( ph -> R e. RR ) $.
  rmrt.2 $e |- ( ph -> 0 < R ) $.
  rmrt.3 $e |- ( ph -> R < 1 ) $.
  $( The chosen square root of the radius is real. $)
  rmrtsqre $p |- ( ph -> ( sqrt ` R ) e. RR ) $=
    wph cR rmrt.1 wph cR wph cR rmrt.1 rmrt.2 elrpd rpge0d resqrtcld $.
  $( The chosen square root of the radius is positive. $)
  rmrtsqpos $p |- ( ph -> 0 < ( sqrt ` R ) ) $=
    wph cR wph cR rmrt.1 rmrt.2 elrpd sqrtgt0d $.
  $( The square root still belongs to the open unit interval. $)
  rmrtsqlt $p |- ( ph -> ( sqrt ` R ) < 1 ) $=
    wph cR csqrt cfv c1 csqrt cfv c1 clt wph cR c1 clt wbr cR csqrt cfv c1
      csqrt cfv clt wbr rmrt.3 wph cR c1 rmrt.1 wph cR wph cR rmrt.1 rmrt.2
      elrpd rpge0d wph 1red wph c1 c1 crp wcel wph 1rp a1i rpge0d sqrtltd
      mpbid c1 csqrt cfv c1 wceq wph sqrt1 a1i breqtrd $.
  $( Positivity of the common denominator. $)
  rmrtden $p |- ( ph -> ( 1 + R ) e. RR+ ) $=
    wph c1 cR c1 crp wcel wph 1rp a1i wph cR rmrt.1 rmrt.2 elrpd rpaddcld $.
  $( The derivative factor belongs to the positive reals. $)
  rmrtrp $p |- ( ph -> ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) e. RR+ ) $=
    wph c2 cR csqrt cfv cmul co c1 cR caddc co wph cR csqrt cfv 2rp wph cR
      csqrt cfv wph cR rmrt.1 rmrt.2 rmrt.3 rmrtsqre wph cR rmrt.1 rmrt.2
      rmrt.3 rmrtsqpos elrpd rmctrl086 wph cR rmrt.1 rmrt.2 rmrt.3 rmrtden
      rpdivcld $.
  $( The derivative factor is real. $)
  rmrtre $p |- ( ph -> ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) e. RR ) $=
    wph c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co wph cR rmrt.1 rmrt.2
      rmrt.3 rmrtrp rpred $.
  $( The derivative factor is positive. $)
  rmrtpos $p |- ( ph -> 0 < ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) ) $=
    wph c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co wph cR rmrt.1 rmrt.2
      rmrt.3 rmrtrp rpgt0d $.
  $( The complementary radius is positive. $)
  rmrtsub $p |- ( ph -> ( 1 - R ) e. RR+ ) $=
    wph c1 cR cmin co wph c1 cR wph 1red rmrt.1 resubcld wph cR c1 clt wbr cc0
      c1 cR cmin co clt wbr rmrt.3 wph cR c1 rmrt.1 wph 1red posdifd mpbid
      elrpd $.
  $( The positive ratio used to measure the radial deficit. $)
  rmrttau $p |- ( ph -> ( ( 1 - R ) / ( 1 + R ) ) e. RR+ ) $=
    wph c1 cR cmin co c1 cR caddc co wph cR rmrt.1 rmrt.2 rmrt.3 rmrtsub wph
      cR rmrt.1 rmrt.2 rmrt.3 rmrtden rpdivcld $.
  $( Difference of the two numerator squares before division. $)
  rmrtpoly $p |- ( ph -> ( ( ( 1 + R ) ^ 2 ) - ( ( 2 x. ( sqrt ` R ) ) ^ 2 ) )
    = ( ( 1 - R ) ^ 2 ) ) $=
    wph c1 cR caddc co c2 cexp co c1 cR cmin co c2 cexp co cmin co c2 cR csqrt
      cfv cmul co c2 cexp co wceq c1 cR caddc co c2 cexp co c2 cR csqrt cfv
      cmul co c2 cexp co cmin co c1 cR cmin co c2 cexp co wceq wph c1 cR caddc
      co c2 cexp co c1 cR cmin co c2 cexp co cmin co c4 cR cmul co c2 cR csqrt
      cfv cmul co c2 cexp co wph c1 cR caddc co c2 cexp co c1 cR cmin co c2
      cexp co cmin co c4 c1 cR cmul co cmul co c4 cR cmul co wph c1 cR wph
      1cnd wph cR rmrt.1 recnd binom2subadd wph c1 cR cmul co cR c4 cmul wph
      cR wph cR rmrt.1 recnd mullidd oveq2d eqtrd wph c2 cR csqrt cfv cmul co
      c2 cexp co c2 c2 cexp co cR csqrt cfv c2 cexp co cmul c4 cR wph c2 cR
      csqrt cfv wph 2cnd wph cR csqrt cfv wph cR rmrt.1 rmrt.2 rmrt.3 rmrtsqre
      recnd sqmuld c2 c2 cexp co c4 wceq wph sq2 a1i wph cR cc wcel cR csqrt
      cfv c2 cexp co cR wceq wph cR rmrt.1 recnd cR sqrtth syl rmts267 eqtr4d
      wph c1 cR caddc co c2 cexp co c1 cR cmin co c2 cexp co c2 cR csqrt cfv
      cmul co c2 cexp co wph c1 cR caddc co wph c1 cR caddc co wph cR rmrt.1
      rmrt.2 rmrt.3 rmrtden rpcnd sqcld wph c1 cR cmin co wph c1 cR cmin co
      wph cR rmrt.1 rmrt.2 rmrt.3 rmrtsub rpcnd sqcld wph c2 cR csqrt cfv cmul
      co wph c2 cR csqrt cfv cmul co wph cR csqrt cfv 2rp wph cR csqrt cfv wph
      cR rmrt.1 rmrt.2 rmrt.3 rmrtsqre wph cR rmrt.1 rmrt.2 rmrt.3 rmrtsqpos
      elrpd rmctrl086 rpcnd sqcld subsub23d mpbid $.
  $( Normalize the polynomial difference by the denominator square. $)
  rmrtfrac $p |- ( ph -> ( ( ( ( 1 + R ) ^ 2 ) - ( ( 2 x. ( sqrt ` R ) ) ^ 2 )
    ) / ( ( 1 + R ) ^ 2 ) ) = ( 1 - ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) ^
    2 ) ) ) $=
    wph c1 cR caddc co c2 cexp co c2 cR csqrt cfv cmul co c2 cexp co cmin co
      c1 cR caddc co c2 cexp co cdiv co c1 cR caddc co c2 cexp co c1 cR caddc
      co c2 cexp co cdiv co c2 cR csqrt cfv cmul co c2 cexp co c1 cR caddc co
      c2 cexp co cdiv co cmin c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv
      co c2 cexp co wph c1 cR caddc co c2 cexp co c2 cR csqrt cfv cmul co c2
      cexp co c1 cR caddc co c2 cexp co wph c1 cR caddc co wph c1 cR caddc co
      wph cR rmrt.1 rmrt.2 rmrt.3 rmrtden rpcnd sqcld wph c2 cR csqrt cfv cmul
      co wph c2 cR csqrt cfv cmul co wph cR csqrt cfv 2rp wph cR csqrt cfv wph
      cR rmrt.1 rmrt.2 rmrt.3 rmrtsqre wph cR rmrt.1 rmrt.2 rmrt.3 rmrtsqpos
      elrpd rmctrl086 rpcnd sqcld wph c1 cR caddc co wph c1 cR caddc co wph cR
      rmrt.1 rmrt.2 rmrt.3 rmrtden rpcnd sqcld wph c1 cR caddc co c2 cexp co
      cc0 wne c1 cR caddc co cc0 wne c1 cR caddc co cc wcel wph c1 cR caddc co
      wph cR rmrt.1 rmrt.2 rmrt.3 rmrtden rpne0d wph c1 cR caddc co wph cR
      rmrt.1 rmrt.2 rmrt.3 rmrtden rpcnd c1 cR caddc co sqne0 rmut134
      divsubdird wph c1 cR caddc co c2 cexp co wph c1 cR caddc co wph c1 cR
      caddc co wph cR rmrt.1 rmrt.2 rmrt.3 rmrtden rpcnd sqcld wph c1 cR caddc
      co c2 cexp co cc0 wne c1 cR caddc co cc0 wne c1 cR caddc co cc wcel wph
      c1 cR caddc co wph cR rmrt.1 rmrt.2 rmrt.3 rmrtden rpne0d wph c1 cR
      caddc co wph cR rmrt.1 rmrt.2 rmrt.3 rmrtden rpcnd c1 cR caddc co sqne0
      rmut134 dividd wph c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co c2
      cexp co c2 cR csqrt cfv cmul co c2 cexp co c1 cR caddc co c2 cexp co
      cdiv co wph c2 cR csqrt cfv cmul co c1 cR caddc co wph c2 cR csqrt cfv
      cmul co wph cR csqrt cfv 2rp wph cR csqrt cfv wph cR rmrt.1 rmrt.2
      rmrt.3 rmrtsqre wph cR rmrt.1 rmrt.2 rmrt.3 rmrtsqpos elrpd rmctrl086
      rpcnd wph c1 cR caddc co wph cR rmrt.1 rmrt.2 rmrt.3 rmrtden rpcnd wph
      c1 cR caddc co wph cR rmrt.1 rmrt.2 rmrt.3 rmrtden rpne0d sqdivd eqcomd
      rmts267 $.
  $( Exact deficit of the squared derivative in the omitted-point step. $)
  rmrtgap $p |- ( ph -> ( 1 - ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) ^ 2 ) )
    = ( ( ( 1 - R ) / ( 1 + R ) ) ^ 2 ) ) $=
    wph c1 cR caddc co c2 cexp co c2 cR csqrt cfv cmul co c2 cexp co cmin co
      c1 cR caddc co c2 cexp co cdiv co c1 cR cmin co c2 cexp co c1 cR caddc
      co c2 cexp co cdiv co c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co
      c2 cexp co cmin co c1 cR cmin co c1 cR caddc co cdiv co c2 cexp co wph
      c1 cR caddc co c2 cexp co c2 cR csqrt cfv cmul co c2 cexp co cmin co c1
      cR cmin co c2 cexp co c1 cR caddc co c2 cexp co cdiv wph cR rmrt.1
      rmrt.2 rmrt.3 rmrtpoly oveq1d wph cR rmrt.1 rmrt.2 rmrt.3 rmrtfrac wph
      c1 cR cmin co c1 cR caddc co cdiv co c2 cexp co c1 cR cmin co c2 cexp co
      c1 cR caddc co c2 cexp co cdiv co wph c1 cR cmin co c1 cR caddc co wph
      c1 cR cmin co wph cR rmrt.1 rmrt.2 rmrt.3 rmrtsub rpcnd wph c1 cR caddc
      co wph cR rmrt.1 rmrt.2 rmrt.3 rmrtden rpcnd wph c1 cR caddc co wph cR
      rmrt.1 rmrt.2 rmrt.3 rmrtden rpne0d sqdivd eqcomd 3eqtr3d $.
  $( The normalized quadratic correction strictly reduces the inverse
    derivative. $)
  rmrate $p |- ( ph -> ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) < 1 ) $=
    wph c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co c1 clt wbr c2 cR csqrt
      cfv cmul co c1 cR caddc co cdiv co c2 cexp co c1 c2 cexp co clt wbr wph
      c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co c2 cexp co c1 c1 c2 cexp
      co clt wph c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co c2 cexp co c1
      clt wbr cc0 c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co c2 cexp co
      cmin co clt wbr wph cc0 c1 cR cmin co c1 cR caddc co cdiv co c2 cexp co
      c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co c2 cexp co cmin co clt
      wph c1 cR cmin co c1 cR caddc co cdiv co wph c1 cR cmin co c1 cR caddc
      co cdiv co wph cR rmrt.1 rmrt.2 rmrt.3 rmrttau rpred wph c1 cR cmin co
      c1 cR caddc co cdiv co wph cR rmrt.1 rmrt.2 rmrt.3 rmrttau rpne0d sqgt0d
      wph cR rmrt.1 rmrt.2 rmrt.3 rmrtgap breqtrrd wph c2 cR csqrt cfv cmul co
      c1 cR caddc co cdiv co c2 cexp co c1 wph c2 cR csqrt cfv cmul co c1 cR
      caddc co cdiv co wph cR rmrt.1 rmrt.2 rmrt.3 rmrtre resqcld wph 1red
      posdifd mpbird c1 c2 cexp co c1 wceq wph sq1 a1i breqtrrd wph c2 cR
      csqrt cfv cmul co c1 cR caddc co cdiv co c1 wph cR rmrt.1 rmrt.2 rmrt.3
      rmrtre wph 1red wph c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co wph
      cR rmrt.1 rmrt.2 rmrt.3 rmrtrp rpge0d wph c1 c1 crp wcel wph 1rp a1i
      rpge0d lt2sqd mpbird $.
${
  rmrtgain.x $e |- ( ph -> X e. RR ) $.
  rmrtgain.p $e |- ( ph -> 0 < X ) $.
  $( Strict gain for the positive forward derivative. $)
  rmrtgain $p |- ( ph -> X < ( X / ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) ) )
    $=
    wph cX c1 cdiv co cX cX c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co
      cdiv co clt wph cX wph cX rmrtgain.x recnd div1d wph c2 cR csqrt cfv
      cmul co c1 cR caddc co cdiv co c1 cX wph cR rmrt.1 rmrt.2 rmrt.3 rmrtrp
      c1 crp wcel wph 1rp a1i wph cX rmrtgain.x rmrtgain.p elrpd wph cR rmrt.1
      rmrt.2 rmrt.3 rmrate ltdiv2dd eqbrtrrd $.
  $( The same strict gain in multiplicative form. $)
  rmrtgain2 $p |- ( ph -> X < ( X x. ( 1 / ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R )
    ) ) ) ) $=
    wph cX cX c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cdiv co cX c1 c2
      cR csqrt cfv cmul co c1 cR caddc co cdiv co cdiv co cmul co clt wph cR
      cX rmrt.1 rmrt.2 rmrt.3 rmrtgain.x rmrtgain.p rmrtgain wph cX c2 cR
      csqrt cfv cmul co c1 cR caddc co cdiv co wph cX rmrtgain.x recnd wph c2
      cR csqrt cfv cmul co c1 cR caddc co cdiv co wph cR rmrt.1 rmrt.2 rmrt.3
      rmrtrp rpcnd wph c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co wph cR
      rmrt.1 rmrt.2 rmrt.3 rmrtrp rpne0d divrecd breqtrd $.
$}

$}

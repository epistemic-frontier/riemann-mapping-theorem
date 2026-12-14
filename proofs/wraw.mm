${
  rmanwfrac.1 $e |- ( ph -> A e. CC ) $.
  rmanwfrac.2 $e |- ( ph -> B e. CC ) $.
  rmanwfrac.3 $e |- ( ph -> X e. CC ) $.
  rmanwfrac.4 $e |- ( ph -> X =/= 0 ) $.
  $( The regularized kernel is a secant error divided by the displacement. $)
  rmanwfrac $p |- ( ph -> ( ( ( A / X ) - B ) / X ) = ( ( A / ( X ^ 2 ) ) - (
    B x. ( 1 / X ) ) ) ) $=
    wph cA cX cdiv co cB cmin co cX cdiv co cA cX cdiv co cX cdiv co cB cX
      cdiv co cmin co cA cX c2 cexp co cdiv co cB c1 cX cdiv co cmul co cmin
      co wph cA cX cdiv co cB cX wph cA cX rmanwfrac.1 rmanwfrac.3 rmanwfrac.4
      divcld rmanwfrac.2 rmanwfrac.3 rmanwfrac.4 divsubdird wph cA cX cdiv co
      cX cdiv co cA cX c2 cexp co cdiv co cB cX cdiv co cB c1 cX cdiv co cmul
      co cmin wph cA cX cdiv co cX cdiv co cA cX cX cmul co cdiv co cA cX c2
      cexp co cdiv co wph cA cX cX rmanwfrac.1 rmanwfrac.3 rmanwfrac.3
      rmanwfrac.4 rmanwfrac.4 divdiv1d wph cX c2 cexp co cX cX cmul co cA cdiv
      wph cX rmanwfrac.3 sqvald oveq2d eqtr4d wph cB cX rmanwfrac.2
      rmanwfrac.3 rmanwfrac.4 divrecd oveq12d eqtrd $.
  rmanwfr.1 $e |- ( ph -> T e. RR+ ) $.
  rmanwfr.2 $e |- ( ph -> ( abs ` ( ( A / X ) - B ) ) < T ) $.
  $( Divide the bound for the secant error by the positive modulus of the
    displacement. $)
  rmanwfr $p |- ( ph -> ( abs ` ( ( A / ( X ^ 2 ) ) - ( B x. ( 1 / X ) ) ) )
    <_ ( T / ( abs ` X ) ) ) $=
    wph cA cX c2 cexp co cdiv co cB c1 cX cdiv co cmul co cmin co cabs cfv cA
      cX cdiv co cB cmin co cabs cfv cX cabs cfv cdiv co cT cX cabs cfv cdiv
      co cle wph cA cX cdiv co cB cmin co cX cdiv co cabs cfv cA cX c2 cexp co
      cdiv co cB c1 cX cdiv co cmul co cmin co cabs cfv cA cX cdiv co cB cmin
      co cabs cfv cX cabs cfv cdiv co wph cA cX cdiv co cB cmin co cX cdiv co
      cA cX c2 cexp co cdiv co cB c1 cX cdiv co cmul co cmin co cabs wph cA cB
      cX rmanwfrac.1 rmanwfrac.2 rmanwfrac.3 rmanwfrac.4 rmanwfrac fveq2d wph
      cA cX cdiv co cB cmin co cX wph cA cX cdiv co cB wph cA cX rmanwfrac.1
      rmanwfrac.3 rmanwfrac.4 divcld rmanwfrac.2 subcld rmanwfrac.3
      rmanwfrac.4 absdivd eqtr3d wph cA cX cdiv co cB cmin co cabs cfv cT cle
      wbr cA cX cdiv co cB cmin co cabs cfv cX cabs cfv cdiv co cT cX cabs cfv
      cdiv co cle wbr wph cA cX cdiv co cB cmin co cabs cfv cT wph cA cX cdiv
      co cB cmin co wph cA cX cdiv co cB wph cA cX rmanwfrac.1 rmanwfrac.3
      rmanwfrac.4 divcld rmanwfrac.2 subcld abscld wph cT rmanwfr.1 rpred
      rmanwfr.2 ltled wph cA cX cdiv co cB cmin co cabs cfv cT cX cabs cfv wph
      cA cX cdiv co cB cmin co wph cA cX cdiv co cB wph cA cX rmanwfrac.1
      rmanwfrac.3 rmanwfrac.4 divcld rmanwfrac.2 subcld abscld wph cT
      rmanwfr.1 rpred wph cX rmanwfrac.3 rmanwfrac.4 absrpcld lediv1d mpbid
      eqbrtrd $.
$}

${
  $d w u $.
  $d w F $.
  $d w T $.
  $d w D $.
  $d w X $.
  $d u F $.
  $d u T $.
  $d u D $.
  $d u X $.
  rmanwraw.1 $e |- ( ph -> F : ( 0 ( ball ` ( abs o. - ) ) 1 ) --> CC ) $.
  rmanwraw.2 $e |- ( ph -> ( 0 ( ball ` ( abs o. - ) ) 1 ) C_ dom ( CC _D F )
    ) $.
  rmanwraw.3 $e |- ( ph -> T e. RR+ ) $.
  rmanwraw.4 $e |- ( ph -> A. u e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } )
    ( ( u =/= 0 /\ ( abs ` ( u - 0 ) ) < D ) -> ( abs ` ( ( ( w e. ( ( 0 (
    ball ` ( abs o. - ) ) 1 ) \ { 0 } ) |-> ( ( ( F ` w ) - ( F ` 0 ) ) / ( w
    - 0 ) ) ) ` u ) - ( ( CC _D F ) ` 0 ) ) ) < T ) ) $.
  rmanwraw.5 $e |- ( ph -> X e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) )
    $.
  rmanwraw.6 $e |- ( ph -> ( abs ` X ) < D ) $.
  $( The derivative definition implies the pointwise bound for the regularized
    Cauchy kernel away from zero. $)
  rmanwraw $p |- ( ph -> ( abs ` ( ( ( ( F ` X ) - ( F ` 0 ) ) / ( X ^ 2 ) ) -
    ( ( ( CC _D F ) ` 0 ) x. ( 1 / X ) ) ) ) <_ ( T / ( abs ` X ) ) ) $=
    wph cX cF cfv cc0 cF cfv cmin co cc0 cc cF cdv co cfv cT cX wph cX cF cfv
      cc0 cF cfv wph cc0 c1 cabs cmin ccom cbl cfv co cc cX cF rmanwraw.1 wph
      cX cc0 c1 cabs cmin ccom cbl cfv co wcel cX cc0 wne wph cX cc0 c1 cabs
      cmin ccom cbl cfv co cc0 csn cdif wcel cX cc0 c1 cabs cmin ccom cbl cfv
      co wcel cX cc0 wne wa rmanwraw.5 cX cc0 c1 cabs cmin ccom cbl cfv co cc0
      eldifsn sylib simpld ffvelcdmd wph cc0 c1 cabs cmin ccom cbl cfv co cc
      cc0 cF rmanwraw.1 cc0 cc0 c1 cabs cmin ccom cbl cfv co wcel wph rmdkb0
      a1i ffvelcdmd subcld wph cc0 c1 cabs cmin ccom cbl cfv co cc0 cF cc0 c1
      cabs cmin ccom cbl cfv co ccnfld ctopn cfv wcel wph rmdkbop a1i
      rmanwraw.1 rmanwraw.2 cc0 cc0 c1 cabs cmin ccom cbl cfv co wcel wph
      rmdkb0 a1i rmangdc wph cc0 c1 cabs cmin ccom cbl cfv co cc cX cc0 c1
      cabs cmin ccom cbl cfv co cc wss wph rmdkbss a1i wph cX cc0 c1 cabs cmin
      ccom cbl cfv co wcel cX cc0 wne wph cX cc0 c1 cabs cmin ccom cbl cfv co
      cc0 csn cdif wcel cX cc0 c1 cabs cmin ccom cbl cfv co wcel cX cc0 wne wa
      rmanwraw.5 cX cc0 c1 cabs cmin ccom cbl cfv co cc0 eldifsn sylib simpld
      sseldd wph cX cc0 c1 cabs cmin ccom cbl cfv co wcel cX cc0 wne wph cX
      cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wcel cX cc0 c1 cabs cmin
      ccom cbl cfv co wcel cX cc0 wne wa rmanwraw.5 cX cc0 c1 cabs cmin ccom
      cbl cfv co cc0 eldifsn sylib simprd rmanwraw.3 wph cX cF cfv cc0 cF cfv
      cmin co cX cc0 cmin co cdiv co cc0 cc cF cdv co cfv cmin co cabs cfv cX
      cF cfv cc0 cF cfv cmin co cX cdiv co cc0 cc cF cdv co cfv cmin co cabs
      cfv cT clt wph cX cF cfv cc0 cF cfv cmin co cX cc0 cmin co cdiv co cc0
      cc cF cdv co cfv cmin co cX cF cfv cc0 cF cfv cmin co cX cdiv co cc0 cc
      cF cdv co cfv cmin co cabs wph cX cF cfv cc0 cF cfv cmin co cX cc0 cmin
      co cdiv co cX cF cfv cc0 cF cfv cmin co cX cdiv co cc0 cc cF cdv co cfv
      cmin wph cX cc0 cmin co cX cX cF cfv cc0 cF cfv cmin co cdiv wph cX wph
      cc0 c1 cabs cmin ccom cbl cfv co cc cX cc0 c1 cabs cmin ccom cbl cfv co
      cc wss wph rmdkbss a1i wph cX cc0 c1 cabs cmin ccom cbl cfv co wcel cX
      cc0 wne wph cX cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wcel cX cc0
      c1 cabs cmin ccom cbl cfv co wcel cX cc0 wne wa rmanwraw.5 cX cc0 c1
      cabs cmin ccom cbl cfv co cc0 eldifsn sylib simpld sseldd subid1d oveq2d
      oveq1d fveq2d wph vw vu cc0 c1 cabs cmin ccom cbl cfv co cD cc0 cT cF cX
      cc0 c1 cabs cmin ccom cbl cfv co ccnfld ctopn cfv wcel wph rmdkbop a1i
      rmanwraw.1 rmanwraw.2 cc0 cc0 c1 cabs cmin ccom cbl cfv co wcel wph
      rmdkb0 a1i rmanwraw.3 rmanwraw.4 wph cX cc0 c1 cabs cmin ccom cbl cfv co
      wcel cX cc0 wne wph cX cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif
      wcel cX cc0 c1 cabs cmin ccom cbl cfv co wcel cX cc0 wne wa rmanwraw.5
      cX cc0 c1 cabs cmin ccom cbl cfv co cc0 eldifsn sylib simpld wph cX cc0
      c1 cabs cmin ccom cbl cfv co wcel cX cc0 wne wph cX cc0 c1 cabs cmin
      ccom cbl cfv co cc0 csn cdif wcel cX cc0 c1 cabs cmin ccom cbl cfv co
      wcel cX cc0 wne wa rmanwraw.5 cX cc0 c1 cabs cmin ccom cbl cfv co cc0
      eldifsn sylib simprd wph cX cc0 cmin co cabs cfv cX cabs cfv cD clt wph
      cX cc0 cmin co cX cabs wph cX wph cc0 c1 cabs cmin ccom cbl cfv co cc cX
      cc0 c1 cabs cmin ccom cbl cfv co cc wss wph rmdkbss a1i wph cX cc0 c1
      cabs cmin ccom cbl cfv co wcel cX cc0 wne wph cX cc0 c1 cabs cmin ccom
      cbl cfv co cc0 csn cdif wcel cX cc0 c1 cabs cmin ccom cbl cfv co wcel cX
      cc0 wne wa rmanwraw.5 cX cc0 c1 cabs cmin ccom cbl cfv co cc0 eldifsn
      sylib simpld sseldd subid1d fveq2d rmanwraw.6 eqbrtrd rmangerr eqbrtrrd
      rmanwfr $.
$}

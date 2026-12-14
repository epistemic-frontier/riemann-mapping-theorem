${
  $d e A $.
  $d e B $.
  rmanmin.1 $e |- ( ph -> A e. RR+ ) $.
  rmanmin.2 $e |- ( ph -> B e. RR+ ) $.
  $( Two positive upper bounds have a common positive lower bound. $)
  rmanmin $p |- ( ph -> E. e e. RR+ ( e <_ A /\ e <_ B ) ) $=
    wph cA cB cle wbr ve cv cA cle wbr ve cv cB cle wbr wa ve crp wrex cB cA
      cle wbr wph cA cB cle wbr ve cv cA cle wbr ve cv cB cle wbr wa ve crp
      wrex wph cA cB cle wbr wa cA crp wcel cA cA cle wbr cA cB cle wbr wa ve
      cv cA cle wbr ve cv cB cle wbr wa ve crp wrex wph cA crp wcel cA cB cle
      wbr rmanmin.1 adantr wph cA cB cle wbr wa cA cA cle wbr cA cB cle wbr
      wph cA cB cle wbr wa cA wph cA cB cle wbr wa cA wph cA crp wcel cA cB
      cle wbr rmanmin.1 adantr rpred leidd wph cA cB cle wbr simpr jca ve cv
      cA cle wbr ve cv cB cle wbr wa cA cA cle wbr cA cB cle wbr wa ve cA crp
      ve cv cA wceq ve cv cA cle wbr cA cA cle wbr ve cv cB cle wbr cA cB cle
      wbr ve cv cA cA cle breq1 ve cv cA cB cle breq1 anbi12d rspcev syl2anc
      ex wph cB cA cle wbr ve cv cA cle wbr ve cv cB cle wbr wa ve crp wrex
      wph cB cA cle wbr wa cB crp wcel cB cA cle wbr cB cB cle wbr wa ve cv cA
      cle wbr ve cv cB cle wbr wa ve crp wrex wph cB crp wcel cB cA cle wbr
      rmanmin.2 adantr wph cB cA cle wbr wa cB cA cle wbr cB cB cle wbr wph cB
      cA cle wbr simpr wph cB cA cle wbr wa cB wph cB cA cle wbr wa cB wph cB
      crp wcel cB cA cle wbr rmanmin.2 adantr rpred leidd jca ve cv cA cle wbr
      ve cv cB cle wbr wa cB cA cle wbr cB cB cle wbr wa ve cB crp ve cv cB
      wceq ve cv cA cle wbr cB cA cle wbr ve cv cB cle wbr cB cB cle wbr ve cv
      cB cA cle breq1 ve cv cB cB cle breq1 anbi12d rspcev syl2anc ex wph cA
      cB wph cA rmanmin.1 rpred wph cB rmanmin.2 rpred letrid mpjaod $.
$}

${
  rmanwpt.1 $e |- ( ph -> R e. RR+ ) $.
  rmanwpt.2 $e |- ( ph -> ( 2 x. R ) < 1 ) $.
  rmanwpt.3 $e |- ( ph -> Z e. CC ) $.
  rmanwpt.4 $e |- ( ph -> R <_ ( abs ` Z ) ) $.
  rmanwpt.5 $e |- ( ph -> ( abs ` Z ) <_ ( 2 x. R ) ) $.
  $( Every point whose modulus lies between the half-side and twice the
    half-side belongs to the punctured disk if twice the half-side is less
    than one. $)
  rmanwpt $p |- ( ph -> Z e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } ) ) $=
    wph cZ cc0 c1 cabs cmin ccom cbl cfv co cc0 wph cZ cc wcel cZ cabs cfv c1
      clt wbr cZ cc0 c1 cabs cmin ccom cbl cfv co wcel rmanwpt.3 wph cZ cabs
      cfv c2 cR cmul co c1 wph cZ rmanwpt.3 abscld wph c2 cR cmul co wph c2 cR
      c2 crp wcel wph 2rp a1i rmanwpt.1 rpmulcld rpred wph 1red rmanwpt.5
      rmanwpt.2 lelttrd cZ rmdkbel sylanbrc wph cZ cc0 wne cc0 cZ cabs cfv clt
      wbr wph cZ cabs cfv wph cZ cabs cfv cR wph cZ rmanwpt.3 abscld rmanwpt.1
      rmanwpt.4 rpgecld rpgt0d wph cZ cc wcel cZ cc0 wne cc0 cZ cabs cfv clt
      wbr wb rmanwpt.3 cZ absgt0 syl mpbird eldifsnd $.
$}

${
  $d j x $.
  $d j R $.
  $d j Z $.
  $d j T $.
  $d j D $.
  $d j F $.
  rmanwub.1 $e |- ( ph -> R e. RR+ ) $.
  rmanwub.2 $e |- ( ph -> ( 2 x. R ) < 1 ) $.
  rmanwub.3 $e |- ( ph -> Z e. CC ) $.
  rmanwub.4 $e |- ( ph -> R <_ ( abs ` Z ) ) $.
  rmanwub.5 $e |- ( ph -> ( abs ` Z ) <_ ( 2 x. R ) ) $.
  rmanwub.6 $e |- ( ph -> T e. RR+ ) $.
  rmanwub.7 $e |- ( ph -> D e. RR+ ) $.
  rmanwub.8 $e |- ( ph -> ( 2 x. R ) < D ) $.
  rmanwub.9 $e |- ( ph -> A. j e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } )
    ( ( abs ` j ) < D -> ( abs ` ( ( x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \
    { 0 } ) |-> ( ( ( ( F ` x ) - ( F ` 0 ) ) / ( x ^ 2 ) ) - ( ( ( CC _D F )
    ` 0 ) x. ( 1 / x ) ) ) ) ` j ) ) <_ ( T / ( abs ` j ) ) ) ) $.
  rmanwub.c $e |- ( ph -> ( ( x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } )
    |-> ( ( ( ( F ` x ) - ( F ` 0 ) ) / ( x ^ 2 ) ) - ( ( ( CC _D F ) ` 0 ) x.
    ( 1 / x ) ) ) ) ` Z ) e. CC ) $.
  $( The pointwise singular bound is uniform on each of the four edges. $)
  rmanwub $p |- ( ph -> ( abs ` ( ( x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ {
    0 } ) |-> ( ( ( ( F ` x ) - ( F ` 0 ) ) / ( x ^ 2 ) ) - ( ( ( CC _D F ) `
    0 ) x. ( 1 / x ) ) ) ) ` Z ) ) <_ ( T / R ) ) $=
    wph cZ vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF cfv cc0
      cF cfv cmin co vx cv c2 cexp co cdiv co cc0 cc cF cdv co cfv c1 vx cv
      cdiv co cmul co cmin co cmpt cfv cabs cfv cT cZ cabs cfv cdiv co cT cR
      cdiv co wph cZ vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF
      cfv cc0 cF cfv cmin co vx cv c2 cexp co cdiv co cc0 cc cF cdv co cfv c1
      vx cv cdiv co cmul co cmin co cmpt cfv rmanwub.c abscld wph cT cZ cabs
      cfv cdiv co wph cT cZ cabs cfv rmanwub.6 wph cZ cabs cfv cR wph cZ
      rmanwub.3 abscld rmanwub.1 rmanwub.4 rpgecld rpdivcld rpred wph cT cR
      cdiv co wph cT cR rmanwub.6 rmanwub.1 rpdivcld rpred wph cZ cabs cfv cD
      clt wbr cZ vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF cfv
      cc0 cF cfv cmin co vx cv c2 cexp co cdiv co cc0 cc cF cdv co cfv c1 vx
      cv cdiv co cmul co cmin co cmpt cfv cabs cfv cT cZ cabs cfv cdiv co cle
      wbr wph cZ cabs cfv c2 cR cmul co cD wph cZ rmanwub.3 abscld wph c2 cR
      cmul co wph c2 cR c2 crp wcel wph 2rp a1i rmanwub.1 rpmulcld rpred wph
      cD rmanwub.7 rpred rmanwub.5 rmanwub.8 lelttrd wph vj cv cabs cfv cD clt
      wbr vj cv vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF cfv
      cc0 cF cfv cmin co vx cv c2 cexp co cdiv co cc0 cc cF cdv co cfv c1 vx
      cv cdiv co cmul co cmin co cmpt cfv cabs cfv cT vj cv cabs cfv cdiv co
      cle wbr wi cZ cabs cfv cD clt wbr cZ vx cc0 c1 cabs cmin ccom cbl cfv co
      cc0 csn cdif vx cv cF cfv cc0 cF cfv cmin co vx cv c2 cexp co cdiv co
      cc0 cc cF cdv co cfv c1 vx cv cdiv co cmul co cmin co cmpt cfv cabs cfv
      cT cZ cabs cfv cdiv co cle wbr wi vj cc0 c1 cabs cmin ccom cbl cfv co
      cc0 csn cdif cZ vj cv cZ wceq vj cv cabs cfv cD clt wbr cZ cabs cfv cD
      clt wbr vj cv vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF
      cfv cc0 cF cfv cmin co vx cv c2 cexp co cdiv co cc0 cc cF cdv co cfv c1
      vx cv cdiv co cmul co cmin co cmpt cfv cabs cfv cT vj cv cabs cfv cdiv
      co cle wbr cZ vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF
      cfv cc0 cF cfv cmin co vx cv c2 cexp co cdiv co cc0 cc cF cdv co cfv c1
      vx cv cdiv co cmul co cmin co cmpt cfv cabs cfv cT cZ cabs cfv cdiv co
      cle wbr vj cv cZ wceq vj cv cabs cfv cZ cabs cfv cD clt vj cv cZ cabs
      fveq2 breq1d vj cv cZ wceq vj cv vx cc0 c1 cabs cmin ccom cbl cfv co cc0
      csn cdif vx cv cF cfv cc0 cF cfv cmin co vx cv c2 cexp co cdiv co cc0 cc
      cF cdv co cfv c1 vx cv cdiv co cmul co cmin co cmpt cfv cabs cfv cZ vx
      cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF cfv cc0 cF cfv
      cmin co vx cv c2 cexp co cdiv co cc0 cc cF cdv co cfv c1 vx cv cdiv co
      cmul co cmin co cmpt cfv cabs cfv cT vj cv cabs cfv cdiv co cT cZ cabs
      cfv cdiv co cle vj cv cZ wceq vj cv vx cc0 c1 cabs cmin ccom cbl cfv co
      cc0 csn cdif vx cv cF cfv cc0 cF cfv cmin co vx cv c2 cexp co cdiv co
      cc0 cc cF cdv co cfv c1 vx cv cdiv co cmul co cmin co cmpt cfv cZ vx cc0
      c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF cfv cc0 cF cfv cmin
      co vx cv c2 cexp co cdiv co cc0 cc cF cdv co cfv c1 vx cv cdiv co cmul
      co cmin co cmpt cfv cabs vj cv cZ vx cc0 c1 cabs cmin ccom cbl cfv co
      cc0 csn cdif vx cv cF cfv cc0 cF cfv cmin co vx cv c2 cexp co cdiv co
      cc0 cc cF cdv co cfv c1 vx cv cdiv co cmul co cmin co cmpt fveq2 fveq2d
      vj cv cZ wceq vj cv cabs cfv cZ cabs cfv cT cdiv vj cv cZ cabs fveq2
      oveq2d breq12d imbi12d rmanwub.9 wph cR cZ rmanwub.1 rmanwub.2 rmanwub.3
      rmanwub.4 rmanwub.5 rmanwpt rspcdva mpd wph cR cZ cabs cfv cT rmanwub.1
      wph cZ cabs cfv cR wph cZ rmanwub.3 abscld rmanwub.1 rmanwub.4 rpgecld
      wph cT rmanwub.6 rpred wph cT rmanwub.6 rpge0d rmanwub.4 lediv2ad letrd
      $.
$}

${
  rmanwcan.1 $e |- ( ph -> R e. RR+ ) $.
  rmanwcan.2 $e |- ( ph -> T e. RR+ ) $.
  $( The perimeter cancels the inverse half-side in the bound for the kernel.
    $)
  rmanwcan $p |- ( ph -> ( ( 4 x. ( 2 x. R ) ) x. ( T / R ) ) = ( 8 x. T ) )
    $=
    wph c4 c2 cR cmul co cmul co cT cR cdiv co cmul co c8 cR cmul co cT cR
      cdiv co cmul co c8 cR cT cR cdiv co cmul co cmul co c8 cT cmul co wph c4
      c2 cR cmul co cmul co c8 cR cmul co cT cR cdiv co cmul wph c4 c2 cmul co
      cR cmul co c4 c2 cR cmul co cmul co c8 cR cmul co wph c4 c2 cR c4 cc
      wcel wph 4cn a1i wph 2cnd wph cR rmanwcan.1 rpcnd mulassd c4 c2 cmul co
      c8 cR cmul 4t2e8 oveq1i eqtr3di oveq1d wph c8 cR cT cR cdiv co c8 cc
      wcel wph 8cn a1i wph cR rmanwcan.1 rpcnd wph cT cR cdiv co wph cT cR
      rmanwcan.2 rmanwcan.1 rpdivcld rpcnd mulassd wph cR cT cR cdiv co cmul
      co cT c8 cmul wph cT cR wph cT rmanwcan.2 rpcnd wph cR rmanwcan.1 rpcnd
      wph cR rmanwcan.1 rpne0d divcan2d oveq2d 3eqtrd $.
$}

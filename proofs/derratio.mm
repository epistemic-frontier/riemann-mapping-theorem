  $( The factor eight compensates the square of the half-side and a numerator
    bounded by two. $)
  rmexh8 $p |- ( 8 x. ( ( 1 / 2 ) x. ( 1 / 2 ) ) ) = 2 $=
    c8 c1 c2 cdiv co cmul co c1 c2 cdiv co cmul co c8 c1 c2 cdiv co c1 c2 cdiv
      co cmul co cmul co c2 c8 c1 c2 cdiv co c1 c2 cdiv co 8cn halfcn halfcn
      mulassi c8 c1 c2 cdiv co cmul co c1 c2 cdiv co cmul co c4 c1 c2 cdiv co
      cmul co c2 c8 c1 c2 cdiv co cmul co c4 c1 c2 cdiv co cmul c8 c1 c2 cdiv
      co cmul co c4 c2 c1 c2 cdiv co cmul co cmul co c4 c1 cmul co c4 c4 c2
      cmul co c1 c2 cdiv co cmul co c8 c1 c2 cdiv co cmul co c4 c2 c1 c2 cdiv
      co cmul co cmul co c4 c2 cmul co c8 c1 c2 cdiv co cmul 4t2e8 oveq1i c4
      c2 c1 c2 cdiv co 4cn 2cn halfcn mulassi eqtr3i c2 c1 c2 cdiv co cmul co
      c1 c4 cmul 2thalfe1 oveq2i c4 4cn mulridi 3eqtri oveq1i c4 c1 c2 cdiv co
      cmul co c2 c2 c1 c2 cdiv co cmul co cmul co c2 c1 cmul co c2 c2 c2 cmul
      co c1 c2 cdiv co cmul co c4 c1 c2 cdiv co cmul co c2 c2 c1 c2 cdiv co
      cmul co cmul co c2 c2 cmul co c4 c1 c2 cdiv co cmul 2t2e4 oveq1i c2 c2
      c1 c2 cdiv co 2cn 2cn halfcn mulassi eqtr3i c2 c1 c2 cdiv co cmul co c1
      c2 cmul 2thalfe1 oveq2i c2 2cn mulridi 3eqtri eqtri eqtr3i $.
${
  rmexqbound.1 $e |- ( ph -> X e. ( 0 ( ball ` ( abs o. - ) ) 1 ) ) $.
  rmexqbound.2 $e |- ( ph -> Y e. ( 0 ( ball ` ( abs o. - ) ) 1 ) ) $.
  rmexqbound.3 $e |- ( ph -> Z e. CC ) $.
  rmexqbound.4 $e |- ( ph -> Z =/= 0 ) $.
  rmexqbound.5 $e |- ( ph -> ( 1 / 2 ) <_ ( abs ` Z ) ) $.
  $( Two points in the unit disk differ by at most two. Away from the
    half-radius the quotient by the squared argument has modulus at most
    eight. $)
  rmexqbound $p |- ( ph -> ( abs ` ( ( X - Y ) / ( Z ^ 2 ) ) ) <_ 8 ) $=
    wph cX cY cmin co cZ c2 cexp co cdiv co cabs cfv cX cY cmin co cabs cfv cZ
      c2 cexp co cabs cfv cdiv co c8 cle wph cX cY cmin co cZ c2 cexp co wph
      cX cY wph cX cc wcel cX cabs cfv c1 clt wbr wph cX cc0 c1 cabs cmin ccom
      cbl cfv co wcel cX cc wcel cX cabs cfv c1 clt wbr wa rmexqbound.1 cX
      rmdkbel sylib simpld wph cY cc wcel cY cabs cfv c1 clt wbr wph cY cc0 c1
      cabs cmin ccom cbl cfv co wcel cY cc wcel cY cabs cfv c1 clt wbr wa
      rmexqbound.2 cY rmdkbel sylib simpld subcld wph cZ rmexqbound.3 sqcld
      wph cZ c2 cexp co cc0 wne cZ cc0 wne rmexqbound.4 wph cZ cc wcel cZ c2
      cexp co cc0 wne cZ cc0 wne wb rmexqbound.3 cZ sqne0 syl mpbird absdivd
      wph cX cY cmin co cabs cfv cZ c2 cexp co cabs cfv cdiv co c8 cle wbr cX
      cY cmin co cabs cfv c8 cZ c2 cexp co cabs cfv cmul co cle wbr wph cX cY
      cmin co cabs cfv c2 c8 cZ c2 cexp co cabs cfv cmul co wph cX cY cmin co
      wph cX cY wph cX cc wcel cX cabs cfv c1 clt wbr wph cX cc0 c1 cabs cmin
      ccom cbl cfv co wcel cX cc wcel cX cabs cfv c1 clt wbr wa rmexqbound.1
      cX rmdkbel sylib simpld wph cY cc wcel cY cabs cfv c1 clt wbr wph cY cc0
      c1 cabs cmin ccom cbl cfv co wcel cY cc wcel cY cabs cfv c1 clt wbr wa
      rmexqbound.2 cY rmdkbel sylib simpld subcld abscld c2 cr wcel wph 2re
      a1i wph c8 cZ c2 cexp co cabs cfv c8 cr wcel wph 8re a1i wph cZ c2 cexp
      co wph cZ rmexqbound.3 sqcld abscld remulcld wph cX cY cmin co cabs cfv
      c1 c1 caddc co c2 cle wph cX cY c1 wph cX cc wcel cX cabs cfv c1 clt wbr
      wph cX cc0 c1 cabs cmin ccom cbl cfv co wcel cX cc wcel cX cabs cfv c1
      clt wbr wa rmexqbound.1 cX rmdkbel sylib simpld wph cY cc wcel cY cabs
      cfv c1 clt wbr wph cY cc0 c1 cabs cmin ccom cbl cfv co wcel cY cc wcel
      cY cabs cfv c1 clt wbr wa rmexqbound.2 cY rmdkbel sylib simpld c1 cr
      wcel wph 1re a1i wph cX cabs cfv c1 wph cX wph cX cc wcel cX cabs cfv c1
      clt wbr wph cX cc0 c1 cabs cmin ccom cbl cfv co wcel cX cc wcel cX cabs
      cfv c1 clt wbr wa rmexqbound.1 cX rmdkbel sylib simpld abscld c1 cr wcel
      wph 1re a1i wph cX cc wcel cX cabs cfv c1 clt wbr wph cX cc0 c1 cabs
      cmin ccom cbl cfv co wcel cX cc wcel cX cabs cfv c1 clt wbr wa
      rmexqbound.1 cX rmdkbel sylib simprd ltled wph cY cabs cfv c1 wph cY wph
      cY cc wcel cY cabs cfv c1 clt wbr wph cY cc0 c1 cabs cmin ccom cbl cfv
      co wcel cY cc wcel cY cabs cfv c1 clt wbr wa rmexqbound.2 cY rmdkbel
      sylib simpld abscld c1 cr wcel wph 1re a1i wph cY cc wcel cY cabs cfv c1
      clt wbr wph cY cc0 c1 cabs cmin ccom cbl cfv co wcel cY cc wcel cY cabs
      cfv c1 clt wbr wa rmexqbound.2 cY rmdkbel sylib simprd ltled rmexabssub
      c1 c1 caddc co c2 wceq wph 1p1e2 a1i breqtrd wph c8 c1 c2 cdiv co c1 c2
      cdiv co cmul co cmul co c2 c8 cZ c2 cexp co cabs cfv cmul co cle c8 c1
      c2 cdiv co c1 c2 cdiv co cmul co cmul co c2 wceq wph rmexh8 a1i wph c1
      c2 cdiv co c1 c2 cdiv co cmul co cZ c2 cexp co cabs cfv c8 wph c1 c2
      cdiv co c1 c2 cdiv co c1 c2 cdiv co cr wcel wph halfre a1i c1 c2 cdiv co
      cr wcel wph halfre a1i remulcld wph cZ c2 cexp co wph cZ rmexqbound.3
      sqcld abscld c8 cr wcel wph 8re a1i wph c8 c8 crp wcel wph 8rp a1i
      rpge0d wph c1 c2 cdiv co c1 c2 cdiv co cmul co cZ cabs cfv cZ cabs cfv
      cmul co cZ c2 cexp co cabs cfv cle wph c1 c2 cdiv co cZ cabs cfv c1 c2
      cdiv co cZ cabs cfv c1 c2 cdiv co cr wcel wph halfre a1i wph cZ
      rmexqbound.3 abscld c1 c2 cdiv co cr wcel wph halfre a1i wph cZ
      rmexqbound.3 abscld cc0 c1 c2 cdiv co cle wbr wph halfge0 a1i cc0 c1 c2
      cdiv co cle wbr wph halfge0 a1i rmexqbound.5 rmexqbound.5 lemul12ad wph
      cZ c2 cexp co cabs cfv cZ cZ cmul co cabs cfv cZ cabs cfv cZ cabs cfv
      cmul co wph cZ c2 cexp co cZ cZ cmul co cabs wph cZ rmexqbound.3 sqvald
      fveq2d wph cZ cZ rmexqbound.3 rmexqbound.3 absmuld eqtrd breqtrrd
      lemul2ad eqbrtrrd letrd wph cX cY cmin co cabs cfv c8 cZ c2 cexp co cabs
      cfv wph cX cY cmin co wph cX cY wph cX cc wcel cX cabs cfv c1 clt wbr
      wph cX cc0 c1 cabs cmin ccom cbl cfv co wcel cX cc wcel cX cabs cfv c1
      clt wbr wa rmexqbound.1 cX rmdkbel sylib simpld wph cY cc wcel cY cabs
      cfv c1 clt wbr wph cY cc0 c1 cabs cmin ccom cbl cfv co wcel cY cc wcel
      cY cabs cfv c1 clt wbr wa rmexqbound.2 cY rmdkbel sylib simpld subcld
      abscld c8 cr wcel wph 8re a1i wph cZ c2 cexp co wph cZ rmexqbound.3
      sqcld wph cZ c2 cexp co cc0 wne cZ cc0 wne rmexqbound.4 wph cZ cc wcel
      cZ c2 cexp co cc0 wne cZ cc0 wne wb rmexqbound.3 cZ sqne0 syl mpbird
      absrpcld ledivmul2d mpbird eqbrtrd $.
$}

${
  rmexratio.1 $e |- ( ph -> Y e. CC ) $.
  rmexratio.2 $e |- ( ph -> Z e. CC ) $.
  rmexratio.3 $e |- ( ph -> D e. CC ) $.
  rmexratio.4 $e |- ( ph -> ( abs ` Y ) <_ ( 4 x. 8 ) ) $.
  rmexratio.5 $e |- ( ph -> 4 <_ ( abs ` Z ) ) $.
  rmexratio.6 $e |- ( ph -> Y = ( D x. Z ) ) $.
  $( Cancel the common positive factor four in the contour estimates. $)
  rmexratio $p |- ( ph -> ( abs ` D ) <_ 8 ) $=
    wph cD cabs cfv c8 cle wbr c4 cD cabs cfv cmul co c4 c8 cmul co cle wbr
      wph c4 cD cabs cfv cmul co cZ cabs cfv cD cabs cfv cmul co c4 c8 cmul co
      wph c4 cD cabs cfv c4 cr wcel wph 4re a1i wph cD rmexratio.3 abscld
      remulcld wph cZ cabs cfv cD cabs cfv wph cZ rmexratio.2 abscld wph cD
      rmexratio.3 abscld remulcld wph c4 c8 c4 cr wcel wph 4re a1i c8 cr wcel
      wph 8re a1i remulcld wph c4 cZ cabs cfv cD cabs cfv c4 cr wcel wph 4re
      a1i wph cZ rmexratio.2 abscld wph cD rmexratio.3 abscld wph cD
      rmexratio.3 absge0d rmexratio.5 lemul1ad wph cY cabs cfv cZ cabs cfv cD
      cabs cfv cmul co c4 c8 cmul co cle wph cY cabs cfv cZ cD cmul co cabs
      cfv cZ cabs cfv cD cabs cfv cmul co wph cY cZ cD cmul co cabs wph cY cD
      cZ cmul co cZ cD cmul co rmexratio.6 wph cD cZ rmexratio.3 rmexratio.2
      mulcomd eqtrd fveq2d wph cZ cD rmexratio.2 rmexratio.3 absmuld eqtrd
      rmexratio.4 eqbrtrrd letrd wph cD cabs cfv c8 c4 wph cD rmexratio.3
      abscld c8 cr wcel wph 8re a1i c4 crp wcel wph 4rp a1i lemul2d mpbird $.
$}

${
  $d x F $.
  $d x Z $.
  rmexwpoint.1 $e |- ( ph -> F : ( 0 ( ball ` ( abs o. - ) ) 1 ) --> CC ) $.
  rmexwpoint.2 $e |- ( ph -> ( 0 ( ball ` ( abs o. - ) ) 1 ) C_ dom ( CC _D F
    ) ) $.
  rmexwpoint.3 $e |- ( ph -> Z e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 } )
    ) $.
  $( The Cauchy remainder is a scaled difference of functions on the punctured
    disk. $)
  rmexwpoint $p |- ( ph -> ( ( x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \ { 0 }
    ) |-> ( ( ( ( F ` x ) - ( F ` 0 ) ) / ( x ^ 2 ) ) - ( ( ( CC _D F ) ` 0 )
    x. ( 1 / x ) ) ) ) ` Z ) = ( ( ( x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) \
    { 0 } ) |-> ( ( ( F ` x ) - ( F ` 0 ) ) / ( x ^ 2 ) ) ) ` Z ) - ( ( ( CC
    _D F ) ` 0 ) x. ( ( x e. ( CC \ { 0 } ) |-> ( 1 / x ) ) ` Z ) ) ) ) $=
    wph cZ vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF cfv cc0
      cF cfv cmin co vx cv c2 cexp co cdiv co cc0 cc cF cdv co cfv c1 vx cv
      cdiv co cmul co cmin co cmpt cfv cZ cF cfv cc0 cF cfv cmin co cZ c2 cexp
      co cdiv co cc0 cc cF cdv co cfv c1 cZ cdiv co cmul co cmin co cZ vx cc0
      c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF cfv cc0 cF cfv cmin
      co vx cv c2 cexp co cdiv co cmpt cfv cc0 cc cF cdv co cfv cZ vx cc cc0
      csn cdif c1 vx cv cdiv co cmpt cfv cmul co cmin co wph vx cF cZ
      rmexwpoint.1 rmexwpoint.2 rmexwpoint.3 rmmbwv wph cZ vx cc0 c1 cabs cmin
      ccom cbl cfv co cc0 csn cdif vx cv cF cfv cc0 cF cfv cmin co vx cv c2
      cexp co cdiv co cmpt cfv cZ cF cfv cc0 cF cfv cmin co cZ c2 cexp co cdiv
      co cc0 cc cF cdv co cfv cZ vx cc cc0 csn cdif c1 vx cv cdiv co cmpt cfv
      cmul co cc0 cc cF cdv co cfv c1 cZ cdiv co cmul co cmin wph vx cF cZ
      rmexwpoint.1 rmexwpoint.2 rmexwpoint.3 rmmbgv wph cZ vx cc cc0 csn cdif
      c1 vx cv cdiv co cmpt cfv c1 cZ cdiv co cc0 cc cF cdv co cfv cmul wph vx
      cZ wph cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc cc0 csn cdif cZ
      cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc cc0 csn cdif wss wph
      rmmbpss a1i rmexwpoint.3 sseldd rmmbkerfv oveq2d oveq12d eqtr4d $.
  rmexgpoint.1 $e |- ( ph -> ran F C_ ( 0 ( ball ` ( abs o. - ) ) 1 ) ) $.
  rmexgpoint.2 $e |- ( ph -> ( 1 / 2 ) <_ ( abs ` Z ) ) $.
  $( The difference quotient on the outer square is bounded by eight. $)
  rmexgpoint $p |- ( ph -> ( abs ` ( ( x e. ( ( 0 ( ball ` ( abs o. - ) ) 1 )
    \ { 0 } ) |-> ( ( ( F ` x ) - ( F ` 0 ) ) / ( x ^ 2 ) ) ) ` Z ) ) <_ 8 )
    $=
    wph cZ vx cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF cfv cc0
      cF cfv cmin co vx cv c2 cexp co cdiv co cmpt cfv cabs cfv cZ cF cfv cc0
      cF cfv cmin co cZ c2 cexp co cdiv co cabs cfv c8 cle wph cZ vx cc0 c1
      cabs cmin ccom cbl cfv co cc0 csn cdif vx cv cF cfv cc0 cF cfv cmin co
      vx cv c2 cexp co cdiv co cmpt cfv cZ cF cfv cc0 cF cfv cmin co cZ c2
      cexp co cdiv co cabs wph vx cF cZ rmexwpoint.1 rmexwpoint.2 rmexwpoint.3
      rmmbgv fveq2d wph cZ cF cfv cc0 cF cfv cZ wph cc0 c1 cabs cmin ccom cbl
      cfv co cc0 c1 cabs cmin ccom cbl cfv co cZ cF wph cF cc0 c1 cabs cmin
      ccom cbl cfv co wfn cF crn cc0 c1 cabs cmin ccom cbl cfv co wss cc0 c1
      cabs cmin ccom cbl cfv co cc0 c1 cabs cmin ccom cbl cfv co cF wf wph cc0
      c1 cabs cmin ccom cbl cfv co cc cF rmexwpoint.1 ffnd rmexgpoint.1 cc0 c1
      cabs cmin ccom cbl cfv co cc0 c1 cabs cmin ccom cbl cfv co cF df-f
      sylanbrc wph cZ cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wcel cZ
      cc0 c1 cabs cmin ccom cbl cfv co wcel rmexwpoint.3 cZ cc0 c1 cabs cmin
      ccom cbl cfv co cc0 csn eldifi syl ffvelcdmd wph cc0 c1 cabs cmin ccom
      cbl cfv co cc0 c1 cabs cmin ccom cbl cfv co cc0 cF wph cF cc0 c1 cabs
      cmin ccom cbl cfv co wfn cF crn cc0 c1 cabs cmin ccom cbl cfv co wss cc0
      c1 cabs cmin ccom cbl cfv co cc0 c1 cabs cmin ccom cbl cfv co cF wf wph
      cc0 c1 cabs cmin ccom cbl cfv co cc cF rmexwpoint.1 ffnd rmexgpoint.1
      cc0 c1 cabs cmin ccom cbl cfv co cc0 c1 cabs cmin ccom cbl cfv co cF
      df-f sylanbrc cc0 cc0 c1 cabs cmin ccom cbl cfv co wcel wph rmdkb0 a1i
      ffvelcdmd wph cZ cc cc0 csn cdif wcel cZ cc wcel wph cc0 c1 cabs cmin
      ccom cbl cfv co cc0 csn cdif cc cc0 csn cdif cZ cc0 c1 cabs cmin ccom
      cbl cfv co cc0 csn cdif cc cc0 csn cdif wss wph rmmbpss a1i rmexwpoint.3
      sseldd cZ cc cc0 csn eldifi syl wph cZ cc cc0 csn cdif wcel cZ cc0 wne
      wph cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc cc0 csn cdif cZ cc0
      c1 cabs cmin ccom cbl cfv co cc0 csn cdif cc cc0 csn cdif wss wph
      rmmbpss a1i rmexwpoint.3 sseldd cZ cc cc0 eldifsni syl rmexgpoint.2
      rmexqbound eqbrtrd $.
$}

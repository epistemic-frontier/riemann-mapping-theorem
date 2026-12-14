  $( Disk automorphisms. The auxiliary parameter S names the complex conjugate
    of T. Keeping it explicit permits literal specialization to a real
    parameter without rewriting nested fractions. $)
${
  rmmbid.1 $e |- ( ph -> T e. CC ) $.
  rmmbid.2 $e |- ( ph -> S e. CC ) $.
  rmmbid.3 $e |- ( ph -> ( * ` T ) = S ) $.
  rmmbid.4 $e |- ( ph -> Z e. CC ) $.
  $( The two squared absolute values have the same mixed term. Its
    cancellation gives the defect identity without any division or disk
    hypothesis. $)
  rmmbid $p |- ( ph -> ( ( ( abs ` ( 1 - ( S x. Z ) ) ) ^ 2 ) - ( ( abs ` ( T
    - Z ) ) ^ 2 ) ) = ( ( 1 - ( ( abs ` Z ) ^ 2 ) ) x. ( 1 - ( ( abs ` T ) ^ 2
    ) ) ) ) $=
    wph c1 cS cZ cmul co cmin co cabs cfv c2 cexp co cT cZ cmin co cabs cfv c2
      cexp co cmin co c1 cT cabs cfv c2 cexp co cZ cabs cfv c2 cexp co cmul co
      caddc co cT cabs cfv c2 cexp co cZ cabs cfv c2 cexp co caddc co cmin co
      c1 cZ cabs cfv c2 cexp co cmin co c1 cT cabs cfv c2 cexp co cmin co cmul
      co wph c1 cS cZ cmul co cmin co cabs cfv c2 cexp co cT cZ cmin co cabs
      cfv c2 cexp co cmin co c1 cT cabs cfv c2 cexp co cZ cabs cfv c2 cexp co
      cmul co caddc co c2 cT cZ ccj cfv cmul co cre cfv cmul co cmin co cT
      cabs cfv c2 cexp co cZ cabs cfv c2 cexp co caddc co c2 cT cZ ccj cfv
      cmul co cre cfv cmul co cmin co cmin co c1 cT cabs cfv c2 cexp co cZ
      cabs cfv c2 cexp co cmul co caddc co cT cabs cfv c2 cexp co cZ cabs cfv
      c2 cexp co caddc co cmin co wph c1 cS cZ cmul co cmin co cabs cfv c2
      cexp co c1 cT cabs cfv c2 cexp co cZ cabs cfv c2 cexp co cmul co caddc
      co c2 cT cZ ccj cfv cmul co cre cfv cmul co cmin co cT cZ cmin co cabs
      cfv c2 cexp co cT cabs cfv c2 cexp co cZ cabs cfv c2 cexp co caddc co c2
      cT cZ ccj cfv cmul co cre cfv cmul co cmin co cmin wph c1 cS cZ cmul co
      cmin co cabs cfv c2 cexp co c1 cabs cfv c2 cexp co cS cZ cmul co cabs
      cfv c2 cexp co caddc co c2 c1 cS cZ cmul co ccj cfv cmul co cre cfv cmul
      co cmin co c1 cT cabs cfv c2 cexp co cZ cabs cfv c2 cexp co cmul co
      caddc co c2 cT cZ ccj cfv cmul co cre cfv cmul co cmin co wph c1 cc wcel
      cS cZ cmul co cc wcel c1 cS cZ cmul co cmin co cabs cfv c2 cexp co c1
      cabs cfv c2 cexp co cS cZ cmul co cabs cfv c2 cexp co caddc co c2 c1 cS
      cZ cmul co ccj cfv cmul co cre cfv cmul co cmin co wceq wph 1cnd wph cS
      cZ rmmbid.2 rmmbid.4 mulcld c1 cS cZ cmul co sqabssub syl2anc wph c1
      cabs cfv c2 cexp co cS cZ cmul co cabs cfv c2 cexp co caddc co c1 cT
      cabs cfv c2 cexp co cZ cabs cfv c2 cexp co cmul co caddc co c2 c1 cS cZ
      cmul co ccj cfv cmul co cre cfv cmul co c2 cT cZ ccj cfv cmul co cre cfv
      cmul co cmin wph c1 cabs cfv c2 cexp co c1 cS cZ cmul co cabs cfv c2
      cexp co cT cabs cfv c2 cexp co cZ cabs cfv c2 cexp co cmul co caddc wph
      c1 cabs cfv c2 cexp co c1 c2 cexp co c1 wph c1 cabs cfv c1 c2 cexp c1
      cabs cfv c1 wceq wph abs1 a1i oveq1d c1 c2 cexp co c1 wceq wph sq1 a1i
      eqtrd wph cS cZ cmul co cabs cfv c2 cexp co cT cabs cfv cZ cabs cfv cmul
      co c2 cexp co cT cabs cfv c2 cexp co cZ cabs cfv c2 cexp co cmul co wph
      cS cZ cmul co cabs cfv cT cabs cfv cZ cabs cfv cmul co c2 cexp wph cS cZ
      cmul co cabs cfv cS cabs cfv cZ cabs cfv cmul co cT cabs cfv cZ cabs cfv
      cmul co wph cS cZ rmmbid.2 rmmbid.4 absmuld wph cS cabs cfv cT cabs cfv
      cZ cabs cfv cmul wph cS cabs cfv cT ccj cfv cabs cfv cT cabs cfv wph cS
      cT ccj cfv cabs wph cT ccj cfv cS rmmbid.3 eqcomd fveq2d wph cT rmmbid.1
      abscjd eqtrd oveq1d eqtrd oveq1d wph cT cabs cfv cZ cabs cfv wph cT cabs
      cfv wph cT rmmbid.1 abscld recnd wph cZ cabs cfv wph cZ rmmbid.4 abscld
      recnd sqmuld eqtrd oveq12d wph c1 cS cZ cmul co ccj cfv cmul co cre cfv
      cT cZ ccj cfv cmul co cre cfv c2 cmul wph c1 cS cZ cmul co ccj cfv cmul
      co cT cZ ccj cfv cmul co cre wph c1 cS cZ cmul co ccj cfv cmul co cS ccj
      cfv cZ ccj cfv cmul co cT cZ ccj cfv cmul co wph c1 cS cZ cmul co ccj
      cfv cmul co cS cZ cmul co ccj cfv cS ccj cfv cZ ccj cfv cmul co wph cS
      cZ cmul co ccj cfv wph cS cZ cmul co wph cS cZ rmmbid.2 rmmbid.4 mulcld
      cjcld mullidd wph cS cZ rmmbid.2 rmmbid.4 cjmuld eqtrd wph cS ccj cfv cT
      cZ ccj cfv cmul wph cS ccj cfv cT ccj cfv ccj cfv cT wph cS cT ccj cfv
      ccj wph cT ccj cfv cS rmmbid.3 eqcomd fveq2d wph cT rmmbid.1 cjcjd eqtrd
      oveq1d eqtrd fveq2d oveq2d oveq12d eqtrd wph cT cc wcel cZ cc wcel cT cZ
      cmin co cabs cfv c2 cexp co cT cabs cfv c2 cexp co cZ cabs cfv c2 cexp
      co caddc co c2 cT cZ ccj cfv cmul co cre cfv cmul co cmin co wceq
      rmmbid.1 rmmbid.4 cT cZ sqabssub syl2anc oveq12d wph c1 cT cabs cfv c2
      cexp co cZ cabs cfv c2 cexp co cmul co caddc co cT cabs cfv c2 cexp co
      cZ cabs cfv c2 cexp co caddc co c2 cT cZ ccj cfv cmul co cre cfv cmul co
      wph c1 cT cabs cfv c2 cexp co cZ cabs cfv c2 cexp co cmul co wph 1cnd
      wph cT cabs cfv c2 cexp co cZ cabs cfv c2 cexp co wph cT cabs cfv c2
      cexp co wph cT cabs cfv wph cT rmmbid.1 abscld resqcld recnd wph cZ cabs
      cfv c2 cexp co wph cZ cabs cfv wph cZ rmmbid.4 abscld resqcld recnd
      mulcld addcld wph cT cabs cfv c2 cexp co cZ cabs cfv c2 cexp co wph cT
      cabs cfv c2 cexp co wph cT cabs cfv wph cT rmmbid.1 abscld resqcld recnd
      wph cZ cabs cfv c2 cexp co wph cZ cabs cfv wph cZ rmmbid.4 abscld
      resqcld recnd addcld wph c2 cT cZ ccj cfv cmul co cre cfv wph 2cnd wph
      cT cZ ccj cfv cmul co cre cfv wph cT cZ ccj cfv cmul co wph cT cZ ccj
      cfv rmmbid.1 wph cZ rmmbid.4 cjcld mulcld recld recnd mulcld nnncan2d
      eqtrd wph c1 cZ cabs cfv c2 cexp co cmin co c1 cT cabs cfv c2 cexp co
      cmin co cmul co c1 cT cabs cfv c2 cexp co cZ cabs cfv c2 cexp co cmul co
      caddc co cT cabs cfv c2 cexp co cZ cabs cfv c2 cexp co caddc co cmin co
      wph c1 cZ cabs cfv c2 cexp co cmin co c1 cT cabs cfv c2 cexp co cmin co
      cmul co c1 c1 cmul co cT cabs cfv c2 cexp co cZ cabs cfv c2 cexp co cmul
      co caddc co c1 cT cabs cfv c2 cexp co cmul co c1 cZ cabs cfv c2 cexp co
      cmul co caddc co cmin co c1 cT cabs cfv c2 cexp co cZ cabs cfv c2 cexp
      co cmul co caddc co cT cabs cfv c2 cexp co cZ cabs cfv c2 cexp co caddc
      co cmin co wph c1 cZ cabs cfv c2 cexp co c1 cT cabs cfv c2 cexp co wph
      1cnd wph cZ cabs cfv c2 cexp co wph cZ cabs cfv wph cZ rmmbid.4 abscld
      resqcld recnd wph 1cnd wph cT cabs cfv c2 cexp co wph cT cabs cfv wph cT
      rmmbid.1 abscld resqcld recnd mulsubd wph c1 c1 cmul co cT cabs cfv c2
      cexp co cZ cabs cfv c2 cexp co cmul co caddc co c1 cT cabs cfv c2 cexp
      co cZ cabs cfv c2 cexp co cmul co caddc co c1 cT cabs cfv c2 cexp co
      cmul co c1 cZ cabs cfv c2 cexp co cmul co caddc co cT cabs cfv c2 cexp
      co cZ cabs cfv c2 cexp co caddc co cmin wph c1 c1 cmul co c1 cT cabs cfv
      c2 cexp co cZ cabs cfv c2 cexp co cmul co caddc wph c1 wph 1cnd mullidd
      oveq1d wph c1 cT cabs cfv c2 cexp co cmul co cT cabs cfv c2 cexp co c1
      cZ cabs cfv c2 cexp co cmul co cZ cabs cfv c2 cexp co caddc wph cT cabs
      cfv c2 cexp co wph cT cabs cfv c2 cexp co wph cT cabs cfv wph cT
      rmmbid.1 abscld resqcld recnd mullidd wph cZ cabs cfv c2 cexp co wph cZ
      cabs cfv c2 cexp co wph cZ cabs cfv wph cZ rmmbid.4 abscld resqcld recnd
      mullidd oveq12d oveq12d eqtrd eqcomd eqtrd $.
  rmmbstrict.1 $e |- ( ph -> ( abs ` T ) < 1 ) $.
  rmmbstrict.2 $e |- ( ph -> ( abs ` Z ) < 1 ) $.
  $( The denominator strictly dominates the numerator in absolute value on the
    open unit disk. $)
  rmmbstrict $p |- ( ph -> ( abs ` ( T - Z ) ) < ( abs ` ( 1 - ( S x. Z ) ) )
    ) $=
    wph cT cZ cmin co cabs cfv c1 cS cZ cmul co cmin co cabs cfv clt wbr cT cZ
      cmin co cabs cfv c2 cexp co c1 cS cZ cmul co cmin co cabs cfv c2 cexp co
      clt wbr wph cT cZ cmin co cabs cfv c2 cexp co c1 cS cZ cmul co cmin co
      cabs cfv c2 cexp co clt wbr cc0 c1 cS cZ cmul co cmin co cabs cfv c2
      cexp co cT cZ cmin co cabs cfv c2 cexp co cmin co clt wbr wph cc0 c1 cZ
      cabs cfv c2 cexp co cmin co c1 cT cabs cfv c2 cexp co cmin co cmul co c1
      cS cZ cmul co cmin co cabs cfv c2 cexp co cT cZ cmin co cabs cfv c2 cexp
      co cmin co clt wph c1 cZ cabs cfv c2 cexp co cmin co c1 cT cabs cfv c2
      cexp co cmin co wph c1 cZ cabs cfv c2 cexp co wph 1red wph cZ cabs cfv
      wph cZ rmmbid.4 abscld resqcld resubcld wph c1 cT cabs cfv c2 cexp co
      wph 1red wph cT cabs cfv wph cT rmmbid.1 abscld resqcld resubcld wph cZ
      cabs cfv c2 cexp co c1 clt wbr cc0 c1 cZ cabs cfv c2 cexp co cmin co clt
      wbr wph cZ cabs cfv c2 wph cZ rmmbid.4 abscld c2 cn wcel wph 2nn a1i wph
      cZ rmmbid.4 absge0d rmmbstrict.2 explt1d wph cZ cabs cfv c2 cexp co c1
      wph cZ cabs cfv wph cZ rmmbid.4 abscld resqcld wph 1red posdifd mpbid
      wph cT cabs cfv c2 cexp co c1 clt wbr cc0 c1 cT cabs cfv c2 cexp co cmin
      co clt wbr wph cT cabs cfv c2 wph cT rmmbid.1 abscld c2 cn wcel wph 2nn
      a1i wph cT rmmbid.1 absge0d rmmbstrict.1 explt1d wph cT cabs cfv c2 cexp
      co c1 wph cT cabs cfv wph cT rmmbid.1 abscld resqcld wph 1red posdifd
      mpbid mulgt0d wph c1 cS cZ cmul co cmin co cabs cfv c2 cexp co cT cZ
      cmin co cabs cfv c2 cexp co cmin co c1 cZ cabs cfv c2 cexp co cmin co c1
      cT cabs cfv c2 cexp co cmin co cmul co wph cS cT cZ rmmbid.1 rmmbid.2
      rmmbid.3 rmmbid.4 rmmbid eqcomd breqtrd wph cT cZ cmin co cabs cfv c2
      cexp co c1 cS cZ cmul co cmin co cabs cfv c2 cexp co wph cT cZ cmin co
      cabs cfv wph cT cZ cmin co wph cT cZ rmmbid.1 rmmbid.4 subcld abscld
      resqcld wph c1 cS cZ cmul co cmin co cabs cfv wph c1 cS cZ cmul co cmin
      co wph c1 cS cZ cmul co wph 1cnd wph cS cZ rmmbid.2 rmmbid.4 mulcld
      subcld abscld resqcld posdifd mpbird wph cT cZ cmin co cabs cfv c1 cS cZ
      cmul co cmin co cabs cfv wph cT cZ cmin co wph cT cZ rmmbid.1 rmmbid.4
      subcld abscld wph c1 cS cZ cmul co cmin co wph c1 cS cZ cmul co wph 1cnd
      wph cS cZ rmmbid.2 rmmbid.4 mulcld subcld abscld wph cT cZ cmin co wph
      cT cZ rmmbid.1 rmmbid.4 subcld absge0d wph c1 cS cZ cmul co cmin co wph
      c1 cS cZ cmul co wph 1cnd wph cS cZ rmmbid.2 rmmbid.4 mulcld subcld
      absge0d lt2sqd mpbird $.
  $( In particular the fractional linear expression has no pole in the disk.
    $)
  rmmbcden $p |- ( ph -> ( 1 - ( S x. Z ) ) =/= 0 ) $=
    wph c1 cS cZ cmul co cmin co cc0 wne cc0 c1 cS cZ cmul co cmin co cabs cfv
      clt wbr wph cc0 cT cZ cmin co cabs cfv c1 cS cZ cmul co cmin co cabs cfv
      wph 0red wph cT cZ cmin co wph cT cZ rmmbid.1 rmmbid.4 subcld abscld wph
      c1 cS cZ cmul co cmin co wph c1 cS cZ cmul co wph 1cnd wph cS cZ
      rmmbid.2 rmmbid.4 mulcld subcld abscld wph cT cZ cmin co wph cT cZ
      rmmbid.1 rmmbid.4 subcld absge0d wph cS cT cZ rmmbid.1 rmmbid.2 rmmbid.3
      rmmbid.4 rmmbstrict.1 rmmbstrict.2 rmmbstrict lelttrd wph c1 cS cZ cmul
      co cmin co cc wcel c1 cS cZ cmul co cmin co cc0 wne cc0 c1 cS cZ cmul co
      cmin co cabs cfv clt wbr wb wph c1 cS cZ cmul co wph 1cnd wph cS cZ
      rmmbid.2 rmmbid.4 mulcld subcld c1 cS cZ cmul co cmin co absgt0 syl
      mpbird $.
  $( Complex closure of the disk transformation. $)
  rmmbccl $p |- ( ph -> ( ( T - Z ) / ( 1 - ( S x. Z ) ) ) e. CC ) $=
    wph cT cZ cmin co c1 cS cZ cmul co cmin co wph cT cZ rmmbid.1 rmmbid.4
      subcld wph c1 cS cZ cmul co wph 1cnd wph cS cZ rmmbid.2 rmmbid.4 mulcld
      subcld wph cS cT cZ rmmbid.1 rmmbid.2 rmmbid.3 rmmbid.4 rmmbstrict.1
      rmmbstrict.2 rmmbcden divcld $.
  $( The transformation with arbitrary complex parameter in the disk takes the
    open disk into itself. $)
  rmmbclt $p |- ( ph -> ( abs ` ( ( T - Z ) / ( 1 - ( S x. Z ) ) ) ) < 1 ) $=
    wph cT cZ cmin co c1 cS cZ cmul co cmin co cdiv co cabs cfv cT cZ cmin co
      cabs cfv c1 cS cZ cmul co cmin co cabs cfv cdiv co c1 clt wph cT cZ cmin
      co c1 cS cZ cmul co cmin co wph cT cZ rmmbid.1 rmmbid.4 subcld wph c1 cS
      cZ cmul co wph 1cnd wph cS cZ rmmbid.2 rmmbid.4 mulcld subcld wph cS cT
      cZ rmmbid.1 rmmbid.2 rmmbid.3 rmmbid.4 rmmbstrict.1 rmmbstrict.2
      rmmbcden absdivd wph cT cZ cmin co cabs cfv c1 cS cZ cmul co cmin co
      cabs cfv cdiv co c1 clt wbr cT cZ cmin co cabs cfv c1 cS cZ cmul co cmin
      co cabs cfv c1 cmul co clt wbr wph cT cZ cmin co cabs cfv c1 cS cZ cmul
      co cmin co cabs cfv c1 cS cZ cmul co cmin co cabs cfv c1 cmul co clt wph
      cS cT cZ rmmbid.1 rmmbid.2 rmmbid.3 rmmbid.4 rmmbstrict.1 rmmbstrict.2
      rmmbstrict wph c1 cS cZ cmul co cmin co cabs cfv c1 cmul co c1 cS cZ
      cmul co cmin co cabs cfv wph c1 cS cZ cmul co cmin co cabs cfv wph c1 cS
      cZ cmul co cmin co cabs cfv wph c1 cS cZ cmul co cmin co wph c1 cS cZ
      cmul co wph 1cnd wph cS cZ rmmbid.2 rmmbid.4 mulcld subcld abscld recnd
      mulridd eqcomd breqtrd wph cT cZ cmin co cabs cfv c1 c1 cS cZ cmul co
      cmin co cabs cfv wph cT cZ cmin co wph cT cZ rmmbid.1 rmmbid.4 subcld
      abscld wph 1red wph c1 cS cZ cmul co cmin co wph c1 cS cZ cmul co wph
      1cnd wph cS cZ rmmbid.2 rmmbid.4 mulcld subcld wph cS cT cZ rmmbid.1
      rmmbid.2 rmmbid.3 rmmbid.4 rmmbstrict.1 rmmbstrict.2 rmmbcden absrpcld
      ltdivmuld mpbird eqbrtrd $.
$}

${
  rmmob.1 $e |- ( ph -> T e. RR ) $.
  rmmob.2 $e |- ( ph -> 0 <_ T ) $.
  rmmob.3 $e |- ( ph -> T < 1 ) $.
  rmmob.4 $e |- ( ph -> Z e. CC ) $.
  rmmob.5 $e |- ( ph -> ( abs ` Z ) < 1 ) $.
  $( The real-parameter denominator is nonzero. $)
  rmmbden $p |- ( ph -> ( 1 - ( T x. Z ) ) =/= 0 ) $=
    wph cT cT cZ wph cT rmmob.1 recnd wph cT rmmob.1 recnd wph cT rmmob.1
      cjred rmmob.4 wph cT cabs cfv cT c1 clt wph cT rmmob.1 rmmob.2 absidd
      rmmob.3 eqbrtrd rmmob.5 rmmbcden $.
  $( Complex closure for the real-parameter formula. $)
  rmmbcl $p |- ( ph -> ( ( T - Z ) / ( 1 - ( T x. Z ) ) ) e. CC ) $=
    wph cT cT cZ wph cT rmmob.1 recnd wph cT rmmob.1 recnd wph cT rmmob.1
      cjred rmmob.4 wph cT cabs cfv cT c1 clt wph cT rmmob.1 rmmob.2 absidd
      rmmob.3 eqbrtrd rmmob.5 rmmbccl $.
  $( The Mobius transformation from the omitted-point construction preserves
    the open unit disk. $)
  rmmob $p |- ( ph -> ( abs ` ( ( T - Z ) / ( 1 - ( T x. Z ) ) ) ) < 1 ) $=
    wph cT cT cZ wph cT rmmob.1 recnd wph cT rmmob.1 recnd wph cT rmmob.1
      cjred rmmob.4 wph cT cabs cfv cT c1 clt wph cT rmmob.1 rmmob.2 absidd
      rmmob.3 eqbrtrd rmmob.5 rmmbclt $.
  rmmbnz.1 $e |- ( ph -> T =/= Z ) $.
  $( Away from the parameter, the value is nonzero, as needed before taking a
    square root. $)
  rmmbnz $p |- ( ph -> ( ( T - Z ) / ( 1 - ( T x. Z ) ) ) =/= 0 ) $=
    wph cT cZ cmin co c1 cT cZ cmul co cmin co wph cT cZ wph cT rmmob.1 recnd
      rmmob.4 subcld wph c1 cT cZ cmul co wph 1cnd wph cT cZ wph cT rmmob.1
      recnd rmmob.4 mulcld subcld wph cT cZ wph cT rmmob.1 recnd rmmob.4
      rmmbnz.1 subne0d wph cT cZ rmmob.1 rmmob.2 rmmob.3 rmmob.4 rmmob.5
      rmmbden divne0d $.
$}

${
  rmmb0.1 $e |- ( ph -> T e. RR ) $.
  $( The image of the origin is the parameter. $)
  rmmb0 $p |- ( ph -> ( ( T - 0 ) / ( 1 - ( T x. 0 ) ) ) = T ) $=
    wph cT cc0 cmin co c1 cT cc0 cmul co cmin co cdiv co cT c1 cdiv co cT wph
      cT cc0 cmin co cT c1 cT cc0 cmul co cmin co c1 cdiv wph cT wph cT
      rmmb0.1 recnd subid1d wph c1 cT cc0 cmul co cmin co c1 cc0 cmin co c1
      wph cT cc0 cmul co cc0 c1 cmin wph cT wph cT rmmb0.1 recnd mul01d oveq2d
      wph c1 wph 1cnd subid1d eqtrd oveq12d wph cT wph cT rmmb0.1 recnd div1d
      eqtrd $.
$}

${
  rmmbsym.1 $e |- ( ph -> T e. CC ) $.
  rmmbsym.2 $e |- ( ph -> S e. CC ) $.
  rmmbsym.3 $e |- ( ph -> Z e. CC ) $.
  rmmbsym.4 $e |- ( ph -> Y e. CC ) $.
  rmmbsym.5 $e |- ( ph -> ( 1 - ( S x. Z ) ) =/= 0 ) $.
  rmmbsym.6 $e |- ( ph -> ( 1 - ( S x. Y ) ) =/= 0 ) $.
  rmmbsym.7 $e |- ( ph -> ( ( T - Z ) / ( 1 - ( S x. Z ) ) ) = Y ) $.
  $( The graph of this fractional linear map is symmetric whenever both
    denominators are nonzero. Clear the denominators and interchange the two
    arguments. $)
  rmmbsym $p |- ( ph -> ( ( T - Y ) / ( 1 - ( S x. Y ) ) ) = Z ) $=
    wph cT cY cmin co c1 cS cY cmul co cmin co cdiv co cZ wceq cT cY cmin co
      cZ c1 cS cY cmul co cmin co cmul co wceq wph cT cY cmin co cZ cY cS cZ
      cmul co cmul co cmin co cZ c1 cS cY cmul co cmin co cmul co wph cT cZ cY
      cY cS cZ cmul co cmul co rmmbsym.1 rmmbsym.3 rmmbsym.4 wph cY cS cZ cmul
      co rmmbsym.4 wph cS cZ rmmbsym.2 rmmbsym.3 mulcld mulcld wph cT cZ cmin
      co cY c1 cS cZ cmul co cmin co cmul co cY cY cS cZ cmul co cmul co cmin
      co wph cT cZ cmin co c1 cS cZ cmul co cmin co cdiv co cY wceq cT cZ cmin
      co cY c1 cS cZ cmul co cmin co cmul co wceq rmmbsym.7 wph cT cZ cmin co
      cY c1 cS cZ cmul co cmin co wph cT cZ rmmbsym.1 rmmbsym.3 subcld
      rmmbsym.4 wph c1 cS cZ cmul co wph 1cnd wph cS cZ rmmbsym.2 rmmbsym.3
      mulcld subcld rmmbsym.5 divmul3d mpbid wph cY cS cZ cmul co cY cS cZ
      cmul co cmul co rmmbsym.4 wph cS cZ rmmbsym.2 rmmbsym.3 mulcld wph cY cS
      cZ cmul co cmul co eqidd mul1subeqd eqtrd subeqxfrd wph cZ c1 cS cY cmul
      co cmin co cmul co cZ cY cS cZ cmul co cmul co cmin co wph cZ cS cY cmul
      co cY cS cZ cmul co cmul co rmmbsym.3 wph cS cY rmmbsym.2 rmmbsym.4
      mulcld wph cZ cS cY rmmbsym.3 rmmbsym.2 rmmbsym.4 mul13d mul1subeqd
      eqcomd eqtrd wph cT cY cmin co cZ c1 cS cY cmul co cmin co wph cT cY
      rmmbsym.1 rmmbsym.4 subcld rmmbsym.3 wph c1 cS cY cmul co wph 1cnd wph
      cS cY rmmbsym.2 rmmbsym.4 mulcld subcld rmmbsym.6 divmul3d mpbird $.
$}

${
  rmmbcinv.1 $e |- ( ph -> T e. CC ) $.
  rmmbcinv.2 $e |- ( ph -> S e. CC ) $.
  rmmbcinv.3 $e |- ( ph -> ( * ` T ) = S ) $.
  rmmbcinv.4 $e |- ( ph -> Z e. CC ) $.
  rmmbcinv.5 $e |- ( ph -> ( abs ` T ) < 1 ) $.
  rmmbcinv.6 $e |- ( ph -> ( abs ` Z ) < 1 ) $.
  $( The disk self-map with a complex parameter is its own inverse. $)
  rmmbcinv $p |- ( ph -> ( ( T - ( ( T - Z ) / ( 1 - ( S x. Z ) ) ) ) / ( 1 -
    ( S x. ( ( T - Z ) / ( 1 - ( S x. Z ) ) ) ) ) ) = Z ) $=
    wph cS cT cT cZ cmin co c1 cS cZ cmul co cmin co cdiv co cZ rmmbcinv.1
      rmmbcinv.2 rmmbcinv.4 wph cS cT cZ rmmbcinv.1 rmmbcinv.2 rmmbcinv.3
      rmmbcinv.4 rmmbcinv.5 rmmbcinv.6 rmmbccl wph cS cT cZ rmmbcinv.1
      rmmbcinv.2 rmmbcinv.3 rmmbcinv.4 rmmbcinv.5 rmmbcinv.6 rmmbcden wph cS
      cT cT cZ cmin co c1 cS cZ cmul co cmin co cdiv co rmmbcinv.1 rmmbcinv.2
      rmmbcinv.3 wph cS cT cZ rmmbcinv.1 rmmbcinv.2 rmmbcinv.3 rmmbcinv.4
      rmmbcinv.5 rmmbcinv.6 rmmbccl rmmbcinv.5 wph cS cT cZ rmmbcinv.1
      rmmbcinv.2 rmmbcinv.3 rmmbcinv.4 rmmbcinv.5 rmmbcinv.6 rmmbclt rmmbcden
      wph cT cZ cmin co c1 cS cZ cmul co cmin co cdiv co eqidd rmmbsym $.
  rmmbcinj.1 $e |- ( ph -> W e. CC ) $.
  rmmbcinj.2 $e |- ( ph -> ( abs ` W ) < 1 ) $.
  rmmbcinj.3 $e |- ( ph -> ( ( T - Z ) / ( 1 - ( S x. Z ) ) ) = ( ( T - W ) /
    ( 1 - ( S x. W ) ) ) ) $.
  $( Pointwise injectivity of the complex disk involution. $)
  rmmbcinj $p |- ( ph -> Z = W ) $=
    wph cZ cT cT cW cmin co c1 cS cW cmul co cmin co cdiv co cmin co c1 cS cT
      cW cmin co c1 cS cW cmul co cmin co cdiv co cmul co cmin co cdiv co cW
      wph cZ cT cT cZ cmin co c1 cS cZ cmul co cmin co cdiv co cmin co c1 cS
      cT cZ cmin co c1 cS cZ cmul co cmin co cdiv co cmul co cmin co cdiv co
      cT cT cW cmin co c1 cS cW cmul co cmin co cdiv co cmin co c1 cS cT cW
      cmin co c1 cS cW cmul co cmin co cdiv co cmul co cmin co cdiv co wph cT
      cT cZ cmin co c1 cS cZ cmul co cmin co cdiv co cmin co c1 cS cT cZ cmin
      co c1 cS cZ cmul co cmin co cdiv co cmul co cmin co cdiv co cZ wph cS cT
      cZ rmmbcinv.1 rmmbcinv.2 rmmbcinv.3 rmmbcinv.4 rmmbcinv.5 rmmbcinv.6
      rmmbcinv eqcomd wph cT cT cZ cmin co c1 cS cZ cmul co cmin co cdiv co
      cmin co cT cT cW cmin co c1 cS cW cmul co cmin co cdiv co cmin co c1 cS
      cT cZ cmin co c1 cS cZ cmul co cmin co cdiv co cmul co cmin co c1 cS cT
      cW cmin co c1 cS cW cmul co cmin co cdiv co cmul co cmin co cdiv wph cT
      cZ cmin co c1 cS cZ cmul co cmin co cdiv co cT cW cmin co c1 cS cW cmul
      co cmin co cdiv co cT cmin rmmbcinj.3 oveq2d wph cS cT cZ cmin co c1 cS
      cZ cmul co cmin co cdiv co cmul co cS cT cW cmin co c1 cS cW cmul co
      cmin co cdiv co cmul co c1 cmin wph cT cZ cmin co c1 cS cZ cmul co cmin
      co cdiv co cT cW cmin co c1 cS cW cmul co cmin co cdiv co cS cmul
      rmmbcinj.3 oveq2d oveq2d oveq12d eqtrd wph cS cT cW rmmbcinv.1
      rmmbcinv.2 rmmbcinv.3 rmmbcinj.1 rmmbcinv.5 rmmbcinj.2 rmmbcinv eqtrd $.
$}

${
  rmmbinv.1 $e |- ( ph -> T e. RR ) $.
  rmmbinv.2 $e |- ( ph -> 0 <_ T ) $.
  rmmbinv.3 $e |- ( ph -> T < 1 ) $.
  rmmbinv.4 $e |- ( ph -> Z e. CC ) $.
  rmmbinv.5 $e |- ( ph -> ( abs ` Z ) < 1 ) $.
  $( Involutivity in the real-parameter notation of the omitted-point step. $)
  rmmbinv $p |- ( ph -> ( ( T - ( ( T - Z ) / ( 1 - ( T x. Z ) ) ) ) / ( 1 - (
    T x. ( ( T - Z ) / ( 1 - ( T x. Z ) ) ) ) ) ) = Z ) $=
    wph cT cT cZ wph cT rmmbinv.1 recnd wph cT rmmbinv.1 recnd wph cT
      rmmbinv.1 cjred rmmbinv.4 wph cT cabs cfv cT c1 clt wph cT rmmbinv.1
      rmmbinv.2 absidd rmmbinv.3 eqbrtrd rmmbinv.5 rmmbcinv $.
  rmmbinj.1 $e |- ( ph -> W e. CC ) $.
  rmmbinj.2 $e |- ( ph -> ( abs ` W ) < 1 ) $.
  rmmbinj.3 $e |- ( ph -> ( ( T - Z ) / ( 1 - ( T x. Z ) ) ) = ( ( T - W ) / (
    1 - ( T x. W ) ) ) ) $.
  $( Injectivity in the same real-parameter notation. $)
  rmmbinj $p |- ( ph -> Z = W ) $=
    wph cT cT cW cZ wph cT rmmbinv.1 recnd wph cT rmmbinv.1 recnd wph cT
      rmmbinv.1 cjred rmmbinv.4 wph cT cabs cfv cT c1 clt wph cT rmmbinv.1
      rmmbinv.2 absidd rmmbinv.3 eqbrtrd rmmbinv.5 rmmbinj.1 rmmbinj.2
      rmmbinj.3 rmmbcinj $.
$}

${
  rmmbczero.1 $e |- ( ph -> T e. CC ) $.
  rmmbczero.2 $e |- ( ph -> S e. CC ) $.
  $( The complex-parameter formula takes zero to the parameter. $)
  rmmbczero $p |- ( ph -> ( ( T - 0 ) / ( 1 - ( S x. 0 ) ) ) = T ) $=
    wph cT cc0 cmin co c1 cS cc0 cmul co cmin co cdiv co cT c1 cdiv co cT wph
      cT cc0 cmin co cT c1 cS cc0 cmul co cmin co c1 cdiv wph cT rmmbczero.1
      subid1d wph c1 cS cc0 cmul co cmin co c1 cc0 cmin co c1 wph cS cc0 cmul
      co cc0 c1 cmin wph cS rmmbczero.2 mul01d oveq2d wph c1 wph 1cnd subid1d
      eqtrd oveq12d wph cT rmmbczero.1 div1d eqtrd $.
  rmmbct.1 $e |- ( ph -> ( * ` T ) = S ) $.
  rmmbct.2 $e |- ( ph -> ( abs ` T ) < 1 ) $.
  $( The chosen center goes to zero. This is the normalization needed after
    embedding a domain into the disk. $)
  rmmbct $p |- ( ph -> ( ( T - T ) / ( 1 - ( S x. T ) ) ) = 0 ) $=
    wph cT cT cmin co c1 cS cT cmul co cmin co cdiv co cc0 c1 cS cT cmul co
      cmin co cdiv co cc0 wph cT cT cmin co cc0 c1 cS cT cmul co cmin co cdiv
      wph cT rmmbczero.1 subidd oveq1d wph c1 cS cT cmul co cmin co wph c1 cS
      cT cmul co wph 1cnd wph cS cT rmmbczero.2 rmmbczero.1 mulcld subcld wph
      cS cT cT rmmbczero.1 rmmbczero.2 rmmbct.1 rmmbczero.1 rmmbct.2 rmmbct.2
      rmmbcden div0d eqtrd $.
$}

${
  rmmbt.1 $e |- ( ph -> T e. RR ) $.
  rmmbt.2 $e |- ( ph -> 0 <_ T ) $.
  rmmbt.3 $e |- ( ph -> T < 1 ) $.
  $( The unique zero of the real-parameter disk map is attained at the
    parameter. $)
  rmmbt $p |- ( ph -> ( ( T - T ) / ( 1 - ( T x. T ) ) ) = 0 ) $=
    wph cT cT wph cT rmmbt.1 recnd wph cT rmmbt.1 recnd wph cT rmmbt.1 cjred
      wph cT cabs cfv cT c1 clt wph cT rmmbt.1 rmmbt.2 absidd rmmbt.3 eqbrtrd
      rmmbct $.
$}

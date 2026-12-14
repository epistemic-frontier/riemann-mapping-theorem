${
  rmscpara.1 $e |- ( ph -> Z e. CC ) $.
  rmscpara.2 $e |- ( ph -> U e. CC ) $.
  rmscpara.3 $e |- ( ph -> ( abs ` U ) = 1 ) $.
  $( Parallelogram identity for the squared distances to a unit vector and its
    opposite. $)
  rmscpara $p |- ( ph -> ( ( ( abs ` ( U - Z ) ) ^ 2 ) + ( ( abs ` ( U + Z ) )
    ^ 2 ) ) = ( 2 x. ( 1 + ( ( abs ` Z ) ^ 2 ) ) ) ) $=
    wph cU cZ cmin co cabs cfv c2 cexp co cU cZ caddc co cabs cfv c2 cexp co
      caddc co c2 cU cabs cfv c2 cexp co cZ cabs cfv c2 cexp co caddc co cmul
      co c2 c1 cZ cabs cfv c2 cexp co caddc co cmul co wph cU cZ cmin co cabs
      cfv c2 cexp co cU cZ caddc co cabs cfv c2 cexp co caddc co cU cabs cfv
      c2 cexp co cZ cabs cfv c2 cexp co caddc co cU cabs cfv c2 cexp co cZ
      cabs cfv c2 cexp co caddc co caddc co c2 cU cabs cfv c2 cexp co cZ cabs
      cfv c2 cexp co caddc co cmul co wph cU cZ cmin co cabs cfv c2 cexp co cU
      cZ caddc co cabs cfv c2 cexp co caddc co cU cabs cfv c2 cexp co cZ cabs
      cfv c2 cexp co caddc co c2 cU cZ ccj cfv cmul co cre cfv cmul co cmin co
      cU cabs cfv c2 cexp co cZ cabs cfv c2 cexp co caddc co c2 cU cZ ccj cfv
      cmul co cre cfv cmul co caddc co caddc co cU cabs cfv c2 cexp co cZ cabs
      cfv c2 cexp co caddc co cU cabs cfv c2 cexp co cZ cabs cfv c2 cexp co
      caddc co caddc co wph cU cZ cmin co cabs cfv c2 cexp co cU cabs cfv c2
      cexp co cZ cabs cfv c2 cexp co caddc co c2 cU cZ ccj cfv cmul co cre cfv
      cmul co cmin co cU cZ caddc co cabs cfv c2 cexp co cU cabs cfv c2 cexp
      co cZ cabs cfv c2 cexp co caddc co c2 cU cZ ccj cfv cmul co cre cfv cmul
      co caddc co caddc wph cU cc wcel cZ cc wcel cU cZ cmin co cabs cfv c2
      cexp co cU cabs cfv c2 cexp co cZ cabs cfv c2 cexp co caddc co c2 cU cZ
      ccj cfv cmul co cre cfv cmul co cmin co wceq rmscpara.2 rmscpara.1 cU cZ
      sqabssub syl2anc wph cU cc wcel cZ cc wcel cU cZ caddc co cabs cfv c2
      cexp co cU cabs cfv c2 cexp co cZ cabs cfv c2 cexp co caddc co c2 cU cZ
      ccj cfv cmul co cre cfv cmul co caddc co wceq rmscpara.2 rmscpara.1 cU
      cZ sqabsadd syl2anc oveq12d wph cU cabs cfv c2 cexp co cZ cabs cfv c2
      cexp co caddc co c2 cU cZ ccj cfv cmul co cre cfv cmul co cU cabs cfv c2
      cexp co cZ cabs cfv c2 cexp co caddc co wph cU cabs cfv c2 cexp co cZ
      cabs cfv c2 cexp co wph cU cabs cfv wph cU cabs cfv wph cU rmscpara.2
      abscld recnd sqcld wph cZ cabs cfv wph cZ cabs cfv wph cZ rmscpara.1
      abscld recnd sqcld addcld wph c2 cU cZ ccj cfv cmul co cre cfv wph 2cnd
      wph cU cZ ccj cfv cmul co cre cfv wph cU cZ ccj cfv cmul co wph cU cZ
      ccj cfv rmscpara.2 wph cZ rmscpara.1 cjcld mulcld recld recnd mulcld wph
      cU cabs cfv c2 cexp co cZ cabs cfv c2 cexp co wph cU cabs cfv wph cU
      cabs cfv wph cU rmscpara.2 abscld recnd sqcld wph cZ cabs cfv wph cZ
      cabs cfv wph cZ rmscpara.1 abscld recnd sqcld addcld nppcan3d eqtrd wph
      c2 cU cabs cfv c2 cexp co cZ cabs cfv c2 cexp co caddc co cmul co cU
      cabs cfv c2 cexp co cZ cabs cfv c2 cexp co caddc co cU cabs cfv c2 cexp
      co cZ cabs cfv c2 cexp co caddc co caddc co wph cU cabs cfv c2 cexp co
      cZ cabs cfv c2 cexp co caddc co wph cU cabs cfv c2 cexp co cZ cabs cfv
      c2 cexp co wph cU cabs cfv wph cU cabs cfv wph cU rmscpara.2 abscld
      recnd sqcld wph cZ cabs cfv wph cZ cabs cfv wph cZ rmscpara.1 abscld
      recnd sqcld addcld 2timesd eqcomd eqtrd wph cU cabs cfv c2 cexp co cZ
      cabs cfv c2 cexp co caddc co c1 cZ cabs cfv c2 cexp co caddc co c2 cmul
      wph cU cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co caddc wph cU cabs
      cfv c2 cexp co c1 c2 cexp co c1 wph cU cabs cfv c1 c2 cexp rmscpara.3
      oveq1d sq1 eqtrdi oveq1d oveq2d eqtrd $.
$}

${
  rmscopp.1 $e |- ( ph -> Z e. CC ) $.
  rmscopp.2 $e |- ( ph -> U e. CC ) $.
  $( Replace a negative direction by a sum inside the absolute value. $)
  rmscopp $p |- ( ph -> ( ( abs ` ( -u U - Z ) ) ^ 2 ) = ( ( abs ` ( U + Z ) )
    ^ 2 ) ) $=
    wph cU cneg cZ cmin co cabs cfv cU cZ caddc co cabs cfv c2 cexp wph cU cZ
      caddc co cneg cabs cfv cU cneg cZ cmin co cabs cfv cU cZ caddc co cabs
      cfv wph cU cZ caddc co cneg cU cneg cZ cmin co cabs wph cU cZ rmscopp.2
      rmscopp.1 negdi2d fveq2d wph cU cZ caddc co wph cU cZ rmscopp.2
      rmscopp.1 addcld absnegd eqtr3d oveq1d $.
$}

${
  rmscave.1 $e |- ( ph -> A e. RR ) $.
  rmscave.2 $e |- ( ph -> B e. RR ) $.
  rmscave.3 $e |- ( ph -> C e. RR ) $.
  rmscave.4 $e |- ( ph -> D e. RR ) $.
  rmscave.5 $e |- ( ph -> A <_ D ) $.
  rmscave.6 $e |- ( ph -> B <_ D ) $.
  rmscave.7 $e |- ( ph -> ( A + B ) = ( 2 x. C ) ) $.
  $( A common upper bound on two readings also bounds their arithmetic mean.
    $)
  rmscave $p |- ( ph -> C <_ D ) $=
    wph cC cD cle wbr c2 cC cmul co c2 cD cmul co cle wbr wph cA cB caddc co
      c2 cC cmul co c2 cD cmul co cle rmscave.7 wph cA cB caddc co cD cD caddc
      co c2 cD cmul co cle wph cA cB cD cD rmscave.1 rmscave.2 rmscave.4
      rmscave.4 rmscave.5 rmscave.6 le2addd wph cD wph cD rmscave.4 recnd
      2timesd breqtrrd eqbrtrrd wph cC cD c2 rmscave.3 rmscave.4 c2 crp wcel
      wph 2rp a1i lemul2d mpbird $.
$}

${
  rmscouter.1 $e |- ( ph -> Z e. CC ) $.
  rmscouter.2 $e |- ( ph -> U e. CC ) $.
  rmscouter.3 $e |- ( ph -> ( abs ` U ) = 1 ) $.
  rmscouter.4 $e |- ( ph -> L e. RR ) $.
  rmscouter.5 $e |- ( ph -> 1 < L ) $.
  rmscouter.6 $e |- ( ph -> ( abs ` Z ) < 1 ) $.
  rmscouter.7 $e |- ( ph -> ( ( ( abs ` ( U - Z ) ) ^ 2 ) / ( 1 - ( ( abs ` Z
    ) ^ 2 ) ) ) <_ L ) $.
  rmscouter.8 $e |- ( ph -> ( ( ( abs ` ( -u U - Z ) ) ^ 2 ) / ( 1 - ( ( abs `
    Z ) ^ 2 ) ) ) <_ L ) $.
  $( Outer disk bound. Two opposite Cayley readings below the level suffice to
    bound the squared radius. $)
  rmscouter $p |- ( ph -> ( ( abs ` Z ) ^ 2 ) <_ ( ( L - 1 ) / ( L + 1 ) ) )
    $=
    wph cZ cabs cfv c2 cexp co cL c1 cmin co cL c1 caddc co cdiv co cle wbr c1
      cZ cabs cfv c2 cexp co caddc co cL c1 cZ cabs cfv c2 cexp co cmin co
      cmul co cle wbr wph cU cZ cmin co cabs cfv c2 cexp co cU cneg cZ cmin co
      cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co caddc co cL c1 cZ cabs cfv
      c2 cexp co cmin co cmul co wph cU cZ cmin co cabs cfv wph cU cZ cmin co
      wph cU cZ rmscouter.2 rmscouter.1 subcld abscld resqcld wph cU cneg cZ
      cmin co cabs cfv wph cU cneg cZ cmin co wph cU cneg cZ wph cU
      rmscouter.2 negcld rmscouter.1 subcld abscld resqcld wph c1 cZ cabs cfv
      c2 cexp co wph 1red wph cZ cabs cfv wph cZ rmscouter.1 abscld resqcld
      readdcld wph cL c1 cZ cabs cfv c2 cexp co cmin co rmscouter.4 wph c1 cZ
      cabs cfv c2 cexp co wph 1red wph cZ cabs cfv wph cZ rmscouter.1 abscld
      resqcld resubcld remulcld wph cU cZ cmin co cabs cfv c2 cexp co c1 cZ
      cabs cfv c2 cexp co cmin co cdiv co cL cle wbr cU cZ cmin co cabs cfv c2
      cexp co cL c1 cZ cabs cfv c2 cexp co cmin co cmul co cle wbr rmscouter.7
      wph cU cZ cmin co cabs cfv c2 cexp co cL c1 cZ cabs cfv c2 cexp co cmin
      co wph cU cZ cmin co cabs cfv wph cU cZ cmin co wph cU cZ rmscouter.2
      rmscouter.1 subcld abscld resqcld rmscouter.4 wph cZ cabs cfv wph cZ
      rmscouter.1 abscld wph cZ rmscouter.1 absge0d rmscouter.6 rmscden
      ledivmul2d mpbid wph cU cneg cZ cmin co cabs cfv c2 cexp co c1 cZ cabs
      cfv c2 cexp co cmin co cdiv co cL cle wbr cU cneg cZ cmin co cabs cfv c2
      cexp co cL c1 cZ cabs cfv c2 cexp co cmin co cmul co cle wbr rmscouter.8
      wph cU cneg cZ cmin co cabs cfv c2 cexp co cL c1 cZ cabs cfv c2 cexp co
      cmin co wph cU cneg cZ cmin co cabs cfv wph cU cneg cZ cmin co wph cU
      cneg cZ wph cU rmscouter.2 negcld rmscouter.1 subcld abscld resqcld
      rmscouter.4 wph cZ cabs cfv wph cZ rmscouter.1 abscld wph cZ rmscouter.1
      absge0d rmscouter.6 rmscden ledivmul2d mpbid wph cU cZ cmin co cabs cfv
      c2 cexp co cU cneg cZ cmin co cabs cfv c2 cexp co caddc co cU cZ cmin co
      cabs cfv c2 cexp co cU cZ caddc co cabs cfv c2 cexp co caddc co c2 c1 cZ
      cabs cfv c2 cexp co caddc co cmul co wph cU cneg cZ cmin co cabs cfv c2
      cexp co cU cZ caddc co cabs cfv c2 cexp co cU cZ cmin co cabs cfv c2
      cexp co caddc wph cU cZ rmscouter.1 rmscouter.2 rmscopp oveq2d wph cU cZ
      rmscouter.1 rmscouter.2 rmscouter.3 rmscpara eqtrd rmscave wph cZ cabs
      cfv c2 cexp co cL wph cZ cabs cfv wph cZ rmscouter.1 abscld resqcld
      rmscouter.4 rmscouter.5 rmscrad mpbird $.
$}

${
  rmscquad.1 $e |- ( ph -> R e. RR ) $.
  $( Discard one nonnegative square in the real parallelogram identity. $)
  rmscquad $p |- ( ph -> ( ( 1 + R ) ^ 2 ) <_ ( 2 x. ( 1 + ( R ^ 2 ) ) ) ) $=
    wph c1 cR caddc co c2 cexp co c1 cR cmin co c2 cexp co c1 cR caddc co c2
      cexp co caddc co c2 c1 cR c2 cexp co caddc co cmul co cle wph cc0 c1 cR
      cmin co c2 cexp co cle wbr c1 cR caddc co c2 cexp co c1 cR cmin co c2
      cexp co c1 cR caddc co c2 cexp co caddc co cle wbr wph c1 cR cmin co wph
      c1 cR wph 1red rmscquad.1 resubcld sqge0d wph c1 cR caddc co c2 cexp co
      c1 cR cmin co c2 cexp co wph c1 cR caddc co wph c1 cR wph 1red
      rmscquad.1 readdcld resqcld wph c1 cR cmin co wph c1 cR wph 1red
      rmscquad.1 resubcld resqcld addge02d mpbid wph c1 cR cmin co c2 cexp co
      c1 cR caddc co c2 cexp co caddc co c2 c1 cR cabs cfv c2 cexp co caddc co
      cmul co c2 c1 cR c2 cexp co caddc co cmul co wph c1 cR cmin co cabs cfv
      c2 cexp co c1 cR caddc co cabs cfv c2 cexp co caddc co c1 cR cmin co c2
      cexp co c1 cR caddc co c2 cexp co caddc co c2 c1 cR cabs cfv c2 cexp co
      caddc co cmul co wph c1 cR cmin co cabs cfv c2 cexp co c1 cR cmin co c2
      cexp co c1 cR caddc co cabs cfv c2 cexp co c1 cR caddc co c2 cexp co
      caddc wph c1 cR cmin co cr wcel c1 cR cmin co cabs cfv c2 cexp co c1 cR
      cmin co c2 cexp co wceq wph c1 cR wph 1red rmscquad.1 resubcld c1 cR
      cmin co absresq syl wph c1 cR caddc co cr wcel c1 cR caddc co cabs cfv
      c2 cexp co c1 cR caddc co c2 cexp co wceq wph c1 cR wph 1red rmscquad.1
      readdcld c1 cR caddc co absresq syl oveq12d wph c1 cR wph cR rmscquad.1
      recnd wph 1cnd c1 cabs cfv c1 wceq wph abs1 a1i rmscpara eqtr3d wph c1
      cR cabs cfv c2 cexp co caddc co c1 cR c2 cexp co caddc co c2 cmul wph cR
      cabs cfv c2 cexp co cR c2 cexp co c1 caddc wph cR cr wcel cR cabs cfv c2
      cexp co cR c2 cexp co wceq rmscquad.1 cR absresq syl oveq2d oveq2d eqtrd
      breqtrd $.
$}

${
  rmscgap.1 $e |- ( ph -> R e. RR ) $.
  rmscgap.2 $e |- ( ph -> 0 <_ R ) $.
  rmscgap.3 $e |- ( ph -> R < 1 ) $.
  rmscgap.4 $e |- ( ph -> L e. RR ) $.
  rmscgap.5 $e |- ( ph -> 1 < L ) $.
  rmscgap.6 $e |- ( ph -> ( R ^ 2 ) <_ ( ( L - 1 ) / ( L + 1 ) ) ) $.
  $( Uniform gap on a scan level. Only an opposite pair of directions is used,
    yielding a constant of two in place of the sharper four-direction
    estimate. $)
  rmscgap $p |- ( ph -> ( 1 / ( 2 x. L ) ) <_ ( ( 1 - R ) / ( 1 + R ) ) ) $=
    wph c1 cR caddc co c1 cR cmin co c2 cL cmul co c1 wph c1 cR caddc co wph
      c1 cR wph 1red rmscgap.1 readdcld wph c1 cR wph 1red rmscgap.1 cc0 c1
      clt wbr wph 0lt1 a1i rmscgap.2 addgtge0d elrpd wph c1 cR cmin co wph c1
      cR wph 1red rmscgap.1 resubcld wph cR c1 clt wbr cc0 c1 cR cmin co clt
      wbr rmscgap.3 wph cR c1 rmscgap.1 wph 1red posdifd mpbid elrpd wph c2 cL
      c2 crp wcel wph 2rp a1i wph cL rmscgap.4 wph cc0 c1 cL wph 0red wph 1red
      rmscgap.4 cc0 c1 clt wbr wph 0lt1 a1i rmscgap.5 lttrd elrpd rpmulcld c1
      crp wcel wph 1rp a1i wph c1 cR caddc co c1 cR cmin co cdiv co c2 cL cmul
      co c2 cL cmul co c1 cdiv co cle wph c1 cR caddc co c1 cR cmin co cdiv co
      c2 cL cmul co cle wbr c1 cR caddc co c2 cL cmul co c1 cR cmin co cmul co
      cle wbr wph c1 cR caddc co c2 cL cmul co c1 cR cmin co cmul co cle wbr
      c1 cR caddc co c2 cexp co c2 cL cmul co c1 cR c2 cexp co cmin co cmul co
      cle wbr wph c1 cR caddc co c2 cexp co c2 c1 cR c2 cexp co caddc co cmul
      co c2 cL cmul co c1 cR c2 cexp co cmin co cmul co wph c1 cR caddc co wph
      c1 cR wph 1red rmscgap.1 readdcld resqcld wph c2 c1 cR c2 cexp co caddc
      co c2 cr wcel wph 2re a1i wph c1 cR c2 cexp co wph 1red wph cR rmscgap.1
      resqcld readdcld remulcld wph c2 cL cmul co c1 cR c2 cexp co cmin co wph
      c2 cL c2 cr wcel wph 2re a1i rmscgap.4 remulcld wph c1 cR c2 cexp co wph
      1red wph cR rmscgap.1 resqcld resubcld remulcld wph cR rmscgap.1
      rmscquad wph c2 c1 cR c2 cexp co caddc co cmul co c2 cL c1 cR c2 cexp co
      cmin co cmul co cmul co c2 cL cmul co c1 cR c2 cexp co cmin co cmul co
      cle wph c1 cR c2 cexp co caddc co cL c1 cR c2 cexp co cmin co cmul co c2
      wph c1 cR c2 cexp co wph 1red wph cR rmscgap.1 resqcld readdcld wph cL
      c1 cR c2 cexp co cmin co rmscgap.4 wph c1 cR c2 cexp co wph 1red wph cR
      rmscgap.1 resqcld resubcld remulcld c2 cr wcel wph 2re a1i cc0 c2 cle
      wbr wph 0le2 a1i wph cR c2 cexp co cL c1 cmin co cL c1 caddc co cdiv co
      cle wbr c1 cR c2 cexp co caddc co cL c1 cR c2 cexp co cmin co cmul co
      cle wbr rmscgap.6 wph cR c2 cexp co cL wph cR rmscgap.1 resqcld
      rmscgap.4 rmscgap.5 rmscrad mpbid lemul2ad wph c2 cL c1 cR c2 cexp co
      cmin co wph 2cnd wph cL rmscgap.4 recnd wph c1 cR c2 cexp co cmin co wph
      c1 cR c2 cexp co wph 1red wph cR rmscgap.1 resqcld resubcld recnd
      mulassd breqtrrd letrd wph cR c2 cL cmul co rmscgap.1 rmscgap.2 wph c2
      cL c2 cr wcel wph 2re a1i rmscgap.4 remulcld rmscprod mpbird wph c1 cR
      caddc co c2 cL cmul co c1 cR cmin co wph c1 cR wph 1red rmscgap.1
      readdcld wph c2 cL c2 cr wcel wph 2re a1i rmscgap.4 remulcld wph c1 cR
      cmin co wph c1 cR wph 1red rmscgap.1 resubcld wph cR c1 clt wbr cc0 c1
      cR cmin co clt wbr rmscgap.3 wph cR c1 rmscgap.1 wph 1red posdifd mpbid
      elrpd ledivmul2d mpbird wph c2 cL cmul co wph c2 cL cmul co wph c2 cL c2
      crp wcel wph 2rp a1i wph cL rmscgap.4 wph cc0 c1 cL wph 0red wph 1red
      rmscgap.4 cc0 c1 clt wbr wph 0lt1 a1i rmscgap.5 lttrd elrpd rpmulcld
      rpcnd div1d breqtrrd ledivdivd $.
$}

${
  rmscladd.1 $e |- ( ph -> L e. RR ) $.
  rmscladd.2 $e |- ( ph -> 1 < L ) $.
  $( The denominator of the inner radius is positive. $)
  rmscladd $p |- ( ph -> ( L + 1 ) e. RR+ ) $=
    wph cL c1 wph cL rmscladd.1 wph cc0 c1 cL wph 0red wph 1red rmscladd.1 cc0
      c1 clt wbr wph 0lt1 a1i rmscladd.2 lttrd elrpd c1 crp wcel wph 1rp a1i
      rpaddcld $.
$}

${
  rmscrhop.1 $e |- ( ph -> L e. RR ) $.
  rmscrhop.2 $e |- ( ph -> 1 < L ) $.
  $( Every scan level above one admits a positive inner radius. $)
  rmscrhop $p |- ( ph -> ( ( L - 1 ) / ( L + 1 ) ) e. RR+ ) $=
    wph cL c1 cmin co cL c1 caddc co wph cL c1 cmin co wph cL c1 rmscrhop.1
      wph 1red resubcld wph c1 cL clt wbr cc0 cL c1 cmin co clt wbr rmscrhop.2
      wph c1 cL wph 1red rmscrhop.1 posdifd mpbid elrpd wph cL rmscrhop.1
      rmscrhop.2 rmscladd rpdivcld $.
$}

${
  rmscrhol.1 $e |- ( ph -> L e. RR ) $.
  rmscrhol.2 $e |- ( ph -> 1 < L ) $.
  $( The inner radius is strictly smaller than one. $)
  rmscrhol $p |- ( ph -> ( ( L - 1 ) / ( L + 1 ) ) < 1 ) $=
    wph cL c1 cmin co cL c1 caddc co cdiv co c1 clt wbr cL c1 cmin co cL c1
      caddc co c1 cmul co clt wbr wph cL c1 cmin co cL c1 caddc co cL c1 caddc
      co c1 cmul co clt wph cL c1 cmin co cL cL c1 caddc co wph cL c1
      rmscrhol.1 wph 1red resubcld rmscrhol.1 wph cL c1 rmscrhol.1 wph 1red
      readdcld wph cL rmscrhol.1 ltm1d wph cL rmscrhol.1 ltp1d lttrd wph cL c1
      caddc co wph cL c1 caddc co wph cL c1 rmscrhol.1 wph 1red readdcld recnd
      mulridd breqtrrd wph cL c1 cmin co c1 cL c1 caddc co wph cL c1
      rmscrhol.1 wph 1red resubcld wph 1red wph cL rmscrhol.1 rmscrhol.2
      rmscladd ltdivmuld mpbird $.
$}

${
  rmscrad.1 $e |- ( ph -> R e. RR ) $.
  rmscrad.2 $e |- ( ph -> L e. RR ) $.
  rmscrad.3 $e |- ( ph -> 1 < L ) $.
  $( Clear the positive denominator of the inner radius. The same equivalence
    applies to the square of the radius. $)
  rmscrad $p |- ( ph -> ( R <_ ( ( L - 1 ) / ( L + 1 ) ) <-> ( 1 + R ) <_ ( L
    x. ( 1 - R ) ) ) ) $=
    wph cR cL c1 cmin co cL c1 caddc co cdiv co cle wbr c1 cR caddc co cL cL
      cR cmul co cmin co cle wbr c1 cR caddc co cL c1 cR cmin co cmul co cle
      wbr wph cR cL c1 cmin co cL c1 caddc co cdiv co cle wbr cL cR cmul co c1
      cR caddc co caddc co cL cle wbr c1 cR caddc co cL cL cR cmul co cmin co
      cle wbr wph cR cL c1 cmin co cL c1 caddc co cdiv co cle wbr c1 cL cR
      cmul co cR caddc co caddc co cL cle wbr cL cR cmul co c1 cR caddc co
      caddc co cL cle wbr wph cR cL c1 cmin co cL c1 caddc co cdiv co cle wbr
      cL cR cmul co cR caddc co cL c1 cmin co cle wbr c1 cL cR cmul co cR
      caddc co caddc co cL cle wbr wph cL c1 caddc co cR cmul co cL c1 cmin co
      cle wbr cR cL c1 cmin co cL c1 caddc co cdiv co cle wbr cL cR cmul co cR
      caddc co cL c1 cmin co cle wbr wph cR cL c1 cmin co cL c1 caddc co
      rmscrad.1 wph cL c1 rmscrad.2 wph 1red resubcld wph cL rmscrad.2
      rmscrad.3 rmscladd lemuldiv2d wph cL c1 caddc co cR cmul co cL cR cmul
      co cR caddc co cL c1 cmin co cle wph cL cR wph cL rmscrad.2 recnd wph cR
      rmscrad.1 recnd adddirp1d breq1d bitr3d wph c1 cL cR cmul co cR caddc co
      cL wph 1red wph cL cR cmul co cR wph cL cR rmscrad.2 rmscrad.1 remulcld
      rmscrad.1 readdcld rmscrad.2 leaddsub2d bitr4d wph c1 cL cR cmul co cR
      caddc co caddc co cL cR cmul co c1 cR caddc co caddc co cL cle wph c1 cL
      cR cmul co cR wph 1cnd wph cL cR wph cL rmscrad.2 recnd wph cR rmscrad.1
      recnd mulcld wph cR rmscrad.1 recnd add12d breq1d bitrd wph cL cR cmul
      co c1 cR caddc co cL wph cL cR rmscrad.2 rmscrad.1 remulcld wph c1 cR
      wph 1red rmscrad.1 readdcld rmscrad.2 leaddsub2d bitrd wph cL c1 cR cmin
      co cmul co cL cL cR cmul co cmin co c1 cR caddc co cle wph cL c1 cR cmin
      co cmul co cL c1 cmul co cL cR cmul co cmin co cL cL cR cmul co cmin co
      wph cL c1 cR wph cL rmscrad.2 recnd wph 1cnd wph cR rmscrad.1 recnd
      subdid wph cL c1 cmul co cL cL cR cmul co cmin wph cL wph cL rmscrad.2
      recnd mulridd oveq1d eqtrd breq2d bitr4d $.
$}

${
  rmscfactor.1 $e |- ( ph -> R e. CC ) $.
  $( Factor the common denominator of the readings. $)
  rmscfactor $p |- ( ph -> ( ( 1 + R ) x. ( 1 - R ) ) = ( 1 - ( R ^ 2 ) ) ) $=
    wph c1 c2 cexp co cR c2 cexp co cmin co c1 cR caddc co c1 cR cmin co cmul
      co c1 cR c2 cexp co cmin co wph c1 cc wcel cR cc wcel c1 c2 cexp co cR
      c2 cexp co cmin co c1 cR caddc co c1 cR cmin co cmul co wceq wph 1cnd
      rmscfactor.1 c1 cR subsq syl2anc wph c1 c2 cexp co c1 cR c2 cexp co cmin
      c1 c2 cexp co c1 wceq wph sq1 a1i oveq1d eqtr3d $.
$}

${
  rmscprod.1 $e |- ( ph -> R e. RR ) $.
  rmscprod.2 $e |- ( ph -> 0 <_ R ) $.
  rmscprod.3 $e |- ( ph -> L e. RR ) $.
  $( Multiplication by one plus the nonnegative radius preserves order. $)
  rmscprod $p |- ( ph -> ( ( 1 + R ) <_ ( L x. ( 1 - R ) ) <-> ( ( 1 + R ) ^ 2
    ) <_ ( L x. ( 1 - ( R ^ 2 ) ) ) ) ) $=
    wph c1 cR caddc co cL c1 cR cmin co cmul co cle wbr c1 cR caddc co c1 cR
      caddc co cmul co c1 cR caddc co cL c1 cR cmin co cmul co cmul co cle wbr
      c1 cR caddc co c2 cexp co cL c1 cR c2 cexp co cmin co cmul co cle wbr
      wph c1 cR caddc co cL c1 cR cmin co cmul co c1 cR caddc co wph c1 cR wph
      1red rmscprod.1 readdcld wph cL c1 cR cmin co rmscprod.3 wph c1 cR wph
      1red rmscprod.1 resubcld remulcld wph c1 cR caddc co wph c1 cR wph 1red
      rmscprod.1 readdcld wph c1 cR wph 1red rmscprod.1 cc0 c1 clt wbr wph
      0lt1 a1i rmscprod.2 addgtge0d elrpd lemul2d wph c1 cR caddc co c1 cR
      caddc co cmul co c1 cR caddc co c2 cexp co c1 cR caddc co cL c1 cR cmin
      co cmul co cmul co cL c1 cR c2 cexp co cmin co cmul co cle wph c1 cR
      caddc co c2 cexp co c1 cR caddc co c1 cR caddc co cmul co wph c1 cR
      caddc co wph c1 cR wph 1cnd wph cR rmscprod.1 recnd addcld sqvald eqcomd
      wph c1 cR caddc co cL c1 cR cmin co cmul co cmul co cL c1 cR caddc co c1
      cR cmin co cmul co cmul co cL c1 cR c2 cexp co cmin co cmul co wph c1 cR
      caddc co cL c1 cR cmin co wph c1 cR wph 1cnd wph cR rmscprod.1 recnd
      addcld wph cL rmscprod.3 recnd wph c1 cR wph 1cnd wph cR rmscprod.1
      recnd subcld mul12d wph c1 cR caddc co c1 cR cmin co cmul co c1 cR c2
      cexp co cmin co cL cmul wph cR wph cR rmscprod.1 recnd rmscfactor oveq2d
      eqtrd breq12d bitrd $.
$}

${
  rmscden.1 $e |- ( ph -> R e. RR ) $.
  rmscden.2 $e |- ( ph -> 0 <_ R ) $.
  rmscden.3 $e |- ( ph -> R < 1 ) $.
  $( Inside the unit disk the denominator is positive. $)
  rmscden $p |- ( ph -> ( 1 - ( R ^ 2 ) ) e. RR+ ) $=
    wph c1 cR c2 cexp co cmin co wph c1 cR c2 cexp co wph 1red wph cR
      rmscden.1 resqcld resubcld wph cR c2 cexp co c1 clt wbr cc0 c1 cR c2
      cexp co cmin co clt wbr wph cR c2 cexp co c1 c2 cexp co c1 clt wph cR c1
      clt wbr cR c2 cexp co c1 c2 cexp co clt wbr rmscden.3 wph cR c1
      rmscden.1 wph 1red rmscden.2 cc0 c1 cle wbr wph 0le1 a1i lt2sqd mpbid c1
      c2 cexp co c1 wceq wph sq1 a1i breqtrd wph cR c2 cexp co c1 wph cR
      rmscden.1 resqcld wph 1red posdifd mpbid elrpd $.
$}

${
  rmsctri.1 $e |- ( ph -> Z e. CC ) $.
  rmsctri.2 $e |- ( ph -> U e. CC ) $.
  rmsctri.3 $e |- ( ph -> ( abs ` U ) = 1 ) $.
  $( The squared distance to any unit direction is bounded using the triangle
    inequality. $)
  rmsctri $p |- ( ph -> ( ( abs ` ( U - Z ) ) ^ 2 ) <_ ( ( 1 + ( abs ` Z ) ) ^
    2 ) ) $=
    wph cU cZ cmin co cabs cfv c1 cZ cabs cfv caddc co cle wbr cU cZ cmin co
      cabs cfv c2 cexp co c1 cZ cabs cfv caddc co c2 cexp co cle wbr wph cU cZ
      cmin co cabs cfv cU cabs cfv cZ cabs cfv caddc co c1 cZ cabs cfv caddc
      co cle wph cU cc wcel cZ cc wcel cU cZ cmin co cabs cfv cU cabs cfv cZ
      cabs cfv caddc co cle wbr rmsctri.2 rmsctri.1 cU cZ abs2dif2 syl2anc wph
      cU cabs cfv c1 cZ cabs cfv caddc rmsctri.3 oveq1d breqtrd wph cU cZ cmin
      co cabs cfv c1 cZ cabs cfv caddc co wph cU cZ cmin co wph cU cZ
      rmsctri.2 rmsctri.1 subcld abscld wph c1 cZ cabs cfv wph 1red wph cZ
      rmsctri.1 abscld readdcld wph cU cZ cmin co wph cU cZ rmsctri.2
      rmsctri.1 subcld absge0d wph c1 cZ cabs cfv wph 1red wph cZ rmsctri.1
      abscld cc0 c1 cle wbr wph 0le1 a1i wph cZ rmsctri.1 absge0d addge0d
      le2sqd mpbid $.
$}

${
  rmscan.1 $e |- ( ph -> Z e. CC ) $.
  rmscan.2 $e |- ( ph -> U e. CC ) $.
  rmscan.3 $e |- ( ph -> ( abs ` U ) = 1 ) $.
  rmscan.4 $e |- ( ph -> L e. RR ) $.
  rmscan.5 $e |- ( ph -> 1 < L ) $.
  rmscan.6 $e |- ( ph -> ( abs ` Z ) <_ ( ( L - 1 ) / ( L + 1 ) ) ) $.
  $( Inner disk bound for the Cayley scan. A single estimate holds for every
    unit direction, hence for the four coordinate directions. $)
  rmscan $p |- ( ph -> ( ( ( abs ` ( U - Z ) ) ^ 2 ) / ( 1 - ( ( abs ` Z ) ^ 2
    ) ) ) <_ L ) $=
    wph cU cZ cmin co cabs cfv c2 cexp co c1 cZ cabs cfv c2 cexp co cmin co
      cdiv co cL cle wbr cU cZ cmin co cabs cfv c2 cexp co cL c1 cZ cabs cfv
      c2 cexp co cmin co cmul co cle wbr wph cU cZ cmin co cabs cfv c2 cexp co
      c1 cZ cabs cfv caddc co c2 cexp co cL c1 cZ cabs cfv c2 cexp co cmin co
      cmul co wph cU cZ cmin co cabs cfv wph cU cZ cmin co wph cU cZ rmscan.2
      rmscan.1 subcld abscld resqcld wph c1 cZ cabs cfv caddc co wph c1 cZ
      cabs cfv wph 1red wph cZ rmscan.1 abscld readdcld resqcld wph cL c1 cZ
      cabs cfv c2 cexp co cmin co rmscan.4 wph c1 cZ cabs cfv c2 cexp co wph
      1red wph cZ cabs cfv wph cZ rmscan.1 abscld resqcld resubcld remulcld
      wph cU cZ rmscan.1 rmscan.2 rmscan.3 rmsctri wph c1 cZ cabs cfv caddc co
      cL c1 cZ cabs cfv cmin co cmul co cle wbr c1 cZ cabs cfv caddc co c2
      cexp co cL c1 cZ cabs cfv c2 cexp co cmin co cmul co cle wbr wph cZ cabs
      cfv cL c1 cmin co cL c1 caddc co cdiv co cle wbr c1 cZ cabs cfv caddc co
      cL c1 cZ cabs cfv cmin co cmul co cle wbr rmscan.6 wph cZ cabs cfv cL
      wph cZ rmscan.1 abscld rmscan.4 rmscan.5 rmscrad mpbid wph cZ cabs cfv
      cL wph cZ rmscan.1 abscld wph cZ rmscan.1 absge0d rmscan.4 rmscprod
      mpbid letrd wph cU cZ cmin co cabs cfv c2 cexp co cL c1 cZ cabs cfv c2
      cexp co cmin co wph cU cZ cmin co cabs cfv wph cU cZ cmin co wph cU cZ
      rmscan.2 rmscan.1 subcld abscld resqcld rmscan.4 wph cZ cabs cfv wph cZ
      rmscan.1 abscld wph cZ rmscan.1 absge0d wph cZ cabs cfv cL c1 cmin co cL
      c1 caddc co cdiv co c1 wph cZ rmscan.1 abscld wph cL c1 cmin co cL c1
      caddc co cdiv co wph cL rmscan.4 rmscan.5 rmscrhop rpred wph 1red
      rmscan.6 wph cL rmscan.4 rmscan.5 rmscrhol lelttrd rmscden ledivmul2d
      mpbird $.
$}

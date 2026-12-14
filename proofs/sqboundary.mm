${
  rmrtpointlow.1 $e |- ( ph -> U e. RR ) $.
  rmrtpointlow.2 $e |- ( ph -> V e. RR ) $.
  $( The absolute value of the real coordinate is at most the modulus. $)
  rmrtpointx $p |- ( ph -> ( abs ` U ) <_ ( abs ` ( U + ( _i x. V ) ) ) ) $=
    wph cU ci cV cmul co caddc co cre cfv cabs cfv cU cabs cfv cU ci cV cmul
      co caddc co cabs cfv cle wph cU ci cV cmul co caddc co cre cfv cU cabs
      wph cU cV rmrtpointlow.1 rmrtpointlow.2 crred fveq2d wph cU ci cV cmul
      co caddc co cc wcel cU ci cV cmul co caddc co cre cfv cabs cfv cU ci cV
      cmul co caddc co cabs cfv cle wbr wph cU cV rmrtpointlow.1
      rmrtpointlow.2 rmrtpoint cU ci cV cmul co caddc co absrele syl eqbrtrrd
      $.
  $( The absolute value of the imaginary coordinate is at most the modulus. $)
  rmrtpointy $p |- ( ph -> ( abs ` V ) <_ ( abs ` ( U + ( _i x. V ) ) ) ) $=
    wph cU ci cV cmul co caddc co cim cfv cabs cfv cV cabs cfv cU ci cV cmul
      co caddc co cabs cfv cle wph cU ci cV cmul co caddc co cim cfv cV cabs
      wph cU cV rmrtpointlow.1 rmrtpointlow.2 crimd fveq2d wph cU ci cV cmul
      co caddc co cc wcel cU ci cV cmul co caddc co cim cfv cabs cfv cU ci cV
      cmul co caddc co cabs cfv cle wbr wph cU cV rmrtpointlow.1
      rmrtpointlow.2 rmrtpoint cU ci cV cmul co caddc co absimle syl eqbrtrrd
      $.
$}

${
  rmrtsqedge.1 $e |- ( ph -> R e. RR+ ) $.
  rmrtsqedge.2 $e |- ( ph -> T e. ( -u R [,] R ) ) $.
  $( Lower bound along the bottom side in symmetric coordinates. $)
  rmrtsqedge1 $p |- ( ph -> R <_ ( abs ` ( T + ( _i x. -u R ) ) ) ) $=
    wph cR cneg cabs cfv cR cT ci cR cneg cmul co caddc co cabs cfv cle wph cR
      cneg cabs cfv cR cabs cfv cR wph cR wph cR wph cR rmrtsqedge.1 rpred
      recnd absnegd wph cR wph cR rmrtsqedge.1 rpred wph cR rmrtsqedge.1
      rpge0d absidd eqtrd wph cT cR cneg wph cT cr wcel cR cneg cT cle wbr cT
      cR cle wbr wph cT cR cneg cR cicc co wcel cT cr wcel cR cneg cT cle wbr
      cT cR cle wbr w3a rmrtsqedge.2 wph cR cneg cr wcel cR cr wcel cT cR cneg
      cR cicc co wcel cT cr wcel cR cneg cT cle wbr cT cR cle wbr w3a wb wph
      cR wph cR rmrtsqedge.1 rpred renegcld wph cR rmrtsqedge.1 rpred cR cneg
      cR cT elicc2 syl2anc mpbid simp1d wph cR wph cR rmrtsqedge.1 rpred
      renegcld rmrtpointy eqbrtrrd $.
  $( Lower bound along the top side in symmetric coordinates. $)
  rmrtsqedge2 $p |- ( ph -> R <_ ( abs ` ( T + ( _i x. R ) ) ) ) $=
    wph cR cabs cfv cR cT ci cR cmul co caddc co cabs cfv cle wph cR wph cR
      rmrtsqedge.1 rpred wph cR rmrtsqedge.1 rpge0d absidd wph cT cR wph cT cr
      wcel cR cneg cT cle wbr cT cR cle wbr wph cT cR cneg cR cicc co wcel cT
      cr wcel cR cneg cT cle wbr cT cR cle wbr w3a rmrtsqedge.2 wph cR cneg cr
      wcel cR cr wcel cT cR cneg cR cicc co wcel cT cr wcel cR cneg cT cle wbr
      cT cR cle wbr w3a wb wph cR wph cR rmrtsqedge.1 rpred renegcld wph cR
      rmrtsqedge.1 rpred cR cneg cR cT elicc2 syl2anc mpbid simp1d wph cR
      rmrtsqedge.1 rpred rmrtpointy eqbrtrrd $.
  $( Lower bound along the right side in symmetric coordinates. $)
  rmrtsqedge3 $p |- ( ph -> R <_ ( abs ` ( R + ( _i x. T ) ) ) ) $=
    wph cR cabs cfv cR cR ci cT cmul co caddc co cabs cfv cle wph cR wph cR
      rmrtsqedge.1 rpred wph cR rmrtsqedge.1 rpge0d absidd wph cR cT wph cR
      rmrtsqedge.1 rpred wph cT cr wcel cR cneg cT cle wbr cT cR cle wbr wph
      cT cR cneg cR cicc co wcel cT cr wcel cR cneg cT cle wbr cT cR cle wbr
      w3a rmrtsqedge.2 wph cR cneg cr wcel cR cr wcel cT cR cneg cR cicc co
      wcel cT cr wcel cR cneg cT cle wbr cT cR cle wbr w3a wb wph cR wph cR
      rmrtsqedge.1 rpred renegcld wph cR rmrtsqedge.1 rpred cR cneg cR cT
      elicc2 syl2anc mpbid simp1d rmrtpointx eqbrtrrd $.
  $( Lower bound along the left side in symmetric coordinates. $)
  rmrtsqedge4 $p |- ( ph -> R <_ ( abs ` ( -u R + ( _i x. T ) ) ) ) $=
    wph cR cneg cabs cfv cR cR cneg ci cT cmul co caddc co cabs cfv cle wph cR
      cneg cabs cfv cR cabs cfv cR wph cR wph cR wph cR rmrtsqedge.1 rpred
      recnd absnegd wph cR wph cR rmrtsqedge.1 rpred wph cR rmrtsqedge.1
      rpge0d absidd eqtrd wph cR cneg cT wph cR wph cR rmrtsqedge.1 rpred
      renegcld wph cT cr wcel cR cneg cT cle wbr cT cR cle wbr wph cT cR cneg
      cR cicc co wcel cT cr wcel cR cneg cT cle wbr cT cR cle wbr w3a
      rmrtsqedge.2 wph cR cneg cr wcel cR cr wcel cT cR cneg cR cicc co wcel
      cT cr wcel cR cneg cT cle wbr cT cR cle wbr w3a wb wph cR wph cR
      rmrtsqedge.1 rpred renegcld wph cR rmrtsqedge.1 rpred cR cneg cR cT
      elicc2 syl2anc mpbid simp1d rmrtpointx eqbrtrrd $.
$}

${
  $d z R $.
  $d z T $.
  rmrtsqside.1 $e |- ( ph -> R e. RR+ ) $.
  rmrtsqside.2 $e |- ( ph -> T e. ( -u R [,] ( -u R + ( 2 x. R ) ) ) ) $.
  $( The bottom edge belongs to the centered square. $)
  rmrtsqbound1 $p |- ( ph -> ( T + ( _i x. -u R ) ) e. { z e. CC | ( ( Re ` z
    ) e. ( -u R [,] ( -u R + ( 2 x. R ) ) ) /\ ( Im ` z ) e. ( -u R [,] ( -u R
    + ( 2 x. R ) ) ) ) } ) $=
    wph vz c2 cR cmul co cT cR cneg cR cneg cR cneg wph cR wph cR rmrtsqside.1
      rpred renegcld wph cR wph cR rmrtsqside.1 rpred renegcld wph c2 cR c2
      crp wcel wph 2rp a1i rmrtsqside.1 rpmulcld rmrtsqside.2 wph cR cneg cR
      cneg cR cneg c2 cR cmul co caddc co cicc co wcel cR cneg cr wcel cR cneg
      cR cneg cle wbr cR cneg cR cneg c2 cR cmul co caddc co cle wbr w3a wph
      cR cneg cr wcel cR cneg cR cneg cle wbr cR cneg cR cneg c2 cR cmul co
      caddc co cle wbr wph cR wph cR rmrtsqside.1 rpred renegcld wph cR cneg
      wph cR wph cR rmrtsqside.1 rpred renegcld leidd wph cc0 c2 cR cmul co
      cle wbr cR cneg cR cneg c2 cR cmul co caddc co cle wbr wph c2 cR cmul co
      wph c2 cR c2 crp wcel wph 2rp a1i rmrtsqside.1 rpmulcld rpge0d wph cR
      cneg c2 cR cmul co wph cR wph cR rmrtsqside.1 rpred renegcld wph c2 cR
      cmul co wph c2 cR c2 crp wcel wph 2rp a1i rmrtsqside.1 rpmulcld rpred
      addge01d mpbid 3jca wph cR cneg cr wcel cR cneg c2 cR cmul co caddc co
      cr wcel cR cneg cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel cR
      cneg cr wcel cR cneg cR cneg cle wbr cR cneg cR cneg c2 cR cmul co caddc
      co cle wbr w3a wb wph cR wph cR rmrtsqside.1 rpred renegcld wph cR cneg
      c2 cR cmul co wph cR wph cR rmrtsqside.1 rpred renegcld wph c2 cR cmul
      co wph c2 cR c2 crp wcel wph 2rp a1i rmrtsqside.1 rpmulcld rpred
      readdcld cR cneg cR cneg c2 cR cmul co caddc co cR cneg elicc2 syl2anc
      mpbird rmrtsqpt $.
  $( The modulus along the bottom edge lies between the radius and the side
    length. $)
  rmrtsqside1 $p |- ( ph -> ( R <_ ( abs ` ( T + ( _i x. -u R ) ) ) /\ ( abs `
    ( T + ( _i x. -u R ) ) ) <_ ( 2 x. R ) ) ) $=
    wph cR cT ci cR cneg cmul co caddc co cabs cfv cle wbr cT ci cR cneg cmul
      co caddc co cabs cfv c2 cR cmul co cle wbr wph cR cneg cabs cfv cR cT ci
      cR cneg cmul co caddc co cabs cfv cle wph cR cneg cabs cfv cR cabs cfv
      cR wph cR wph cR wph cR rmrtsqside.1 rpred recnd absnegd wph cR wph cR
      rmrtsqside.1 rpred wph cR rmrtsqside.1 rpge0d absidd eqtrd wph cT cR
      cneg wph cT cr wcel cR cneg cT cle wbr cT cR cneg c2 cR cmul co caddc co
      cle wbr wph cT cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel cT cr
      wcel cR cneg cT cle wbr cT cR cneg c2 cR cmul co caddc co cle wbr w3a
      rmrtsqside.2 wph cR cneg cr wcel cR cneg c2 cR cmul co caddc co cr wcel
      cT cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel cT cr wcel cR
      cneg cT cle wbr cT cR cneg c2 cR cmul co caddc co cle wbr w3a wb wph cR
      wph cR rmrtsqside.1 rpred renegcld wph cR cneg c2 cR cmul co wph cR wph
      cR rmrtsqside.1 rpred renegcld wph c2 cR cmul co wph c2 cR c2 crp wcel
      wph 2rp a1i rmrtsqside.1 rpmulcld rpred readdcld cR cneg cR cneg c2 cR
      cmul co caddc co cT elicc2 syl2anc mpbid simp1d wph cR wph cR
      rmrtsqside.1 rpred renegcld rmrtpointy eqbrtrrd wph vz cT ci cR cneg
      cmul co caddc co cR rmrtsqside.1 wph vz cR cT rmrtsqside.1 rmrtsqside.2
      rmrtsqbound1 rmrtsqabs jca $.
  $( The top edge belongs to the centered square. $)
  rmrtsqbound2 $p |- ( ph -> ( T + ( _i x. ( -u R + ( 2 x. R ) ) ) ) e. { z e.
    CC | ( ( Re ` z ) e. ( -u R [,] ( -u R + ( 2 x. R ) ) ) /\ ( Im ` z ) e. (
    -u R [,] ( -u R + ( 2 x. R ) ) ) ) } ) $=
    wph vz c2 cR cmul co cT cR cneg c2 cR cmul co caddc co cR cneg cR cneg wph
      cR wph cR rmrtsqside.1 rpred renegcld wph cR wph cR rmrtsqside.1 rpred
      renegcld wph c2 cR c2 crp wcel wph 2rp a1i rmrtsqside.1 rpmulcld
      rmrtsqside.2 wph cR cneg c2 cR cmul co caddc co cR cneg cR cneg c2 cR
      cmul co caddc co cicc co wcel cR cneg c2 cR cmul co caddc co cr wcel cR
      cneg cR cneg c2 cR cmul co caddc co cle wbr cR cneg c2 cR cmul co caddc
      co cR cneg c2 cR cmul co caddc co cle wbr w3a wph cR cneg c2 cR cmul co
      caddc co cr wcel cR cneg cR cneg c2 cR cmul co caddc co cle wbr cR cneg
      c2 cR cmul co caddc co cR cneg c2 cR cmul co caddc co cle wbr wph cR
      cneg c2 cR cmul co wph cR wph cR rmrtsqside.1 rpred renegcld wph c2 cR
      cmul co wph c2 cR c2 crp wcel wph 2rp a1i rmrtsqside.1 rpmulcld rpred
      readdcld wph cc0 c2 cR cmul co cle wbr cR cneg cR cneg c2 cR cmul co
      caddc co cle wbr wph c2 cR cmul co wph c2 cR c2 crp wcel wph 2rp a1i
      rmrtsqside.1 rpmulcld rpge0d wph cR cneg c2 cR cmul co wph cR wph cR
      rmrtsqside.1 rpred renegcld wph c2 cR cmul co wph c2 cR c2 crp wcel wph
      2rp a1i rmrtsqside.1 rpmulcld rpred addge01d mpbid wph cR cneg c2 cR
      cmul co caddc co wph cR cneg c2 cR cmul co wph cR wph cR rmrtsqside.1
      rpred renegcld wph c2 cR cmul co wph c2 cR c2 crp wcel wph 2rp a1i
      rmrtsqside.1 rpmulcld rpred readdcld leidd 3jca wph cR cneg cr wcel cR
      cneg c2 cR cmul co caddc co cr wcel cR cneg c2 cR cmul co caddc co cR
      cneg cR cneg c2 cR cmul co caddc co cicc co wcel cR cneg c2 cR cmul co
      caddc co cr wcel cR cneg cR cneg c2 cR cmul co caddc co cle wbr cR cneg
      c2 cR cmul co caddc co cR cneg c2 cR cmul co caddc co cle wbr w3a wb wph
      cR wph cR rmrtsqside.1 rpred renegcld wph cR cneg c2 cR cmul co wph cR
      wph cR rmrtsqside.1 rpred renegcld wph c2 cR cmul co wph c2 cR c2 crp
      wcel wph 2rp a1i rmrtsqside.1 rpmulcld rpred readdcld cR cneg cR cneg c2
      cR cmul co caddc co cR cneg c2 cR cmul co caddc co elicc2 syl2anc mpbird
      rmrtsqpt $.
  $( The modulus along the top edge lies between the radius and the side
    length. $)
  rmrtsqside2 $p |- ( ph -> ( R <_ ( abs ` ( T + ( _i x. ( -u R + ( 2 x. R ) )
    ) ) ) /\ ( abs ` ( T + ( _i x. ( -u R + ( 2 x. R ) ) ) ) ) <_ ( 2 x. R ) )
    ) $=
    wph cR cT ci cR cneg c2 cR cmul co caddc co cmul co caddc co cabs cfv cle
      wbr cT ci cR cneg c2 cR cmul co caddc co cmul co caddc co cabs cfv c2 cR
      cmul co cle wbr wph cR cneg c2 cR cmul co caddc co cabs cfv cR cT ci cR
      cneg c2 cR cmul co caddc co cmul co caddc co cabs cfv cle wph cR cneg c2
      cR cmul co caddc co cabs cfv cR cabs cfv cR wph cR cneg c2 cR cmul co
      caddc co cR cabs wph cR rmrtsqside.1 rmrtcenter fveq2d wph cR wph cR
      rmrtsqside.1 rpred wph cR rmrtsqside.1 rpge0d absidd eqtrd wph cT cR
      cneg c2 cR cmul co caddc co wph cT cr wcel cR cneg cT cle wbr cT cR cneg
      c2 cR cmul co caddc co cle wbr wph cT cR cneg cR cneg c2 cR cmul co
      caddc co cicc co wcel cT cr wcel cR cneg cT cle wbr cT cR cneg c2 cR
      cmul co caddc co cle wbr w3a rmrtsqside.2 wph cR cneg cr wcel cR cneg c2
      cR cmul co caddc co cr wcel cT cR cneg cR cneg c2 cR cmul co caddc co
      cicc co wcel cT cr wcel cR cneg cT cle wbr cT cR cneg c2 cR cmul co
      caddc co cle wbr w3a wb wph cR wph cR rmrtsqside.1 rpred renegcld wph cR
      cneg c2 cR cmul co wph cR wph cR rmrtsqside.1 rpred renegcld wph c2 cR
      cmul co wph c2 cR c2 crp wcel wph 2rp a1i rmrtsqside.1 rpmulcld rpred
      readdcld cR cneg cR cneg c2 cR cmul co caddc co cT elicc2 syl2anc mpbid
      simp1d wph cR cneg c2 cR cmul co wph cR wph cR rmrtsqside.1 rpred
      renegcld wph c2 cR cmul co wph c2 cR c2 crp wcel wph 2rp a1i
      rmrtsqside.1 rpmulcld rpred readdcld rmrtpointy eqbrtrrd wph vz cT ci cR
      cneg c2 cR cmul co caddc co cmul co caddc co cR rmrtsqside.1 wph vz cR
      cT rmrtsqside.1 rmrtsqside.2 rmrtsqbound2 rmrtsqabs jca $.
  $( The right edge belongs to the centered square. $)
  rmrtsqbound3 $p |- ( ph -> ( ( -u R + ( 2 x. R ) ) + ( _i x. T ) ) e. { z e.
    CC | ( ( Re ` z ) e. ( -u R [,] ( -u R + ( 2 x. R ) ) ) /\ ( Im ` z ) e. (
    -u R [,] ( -u R + ( 2 x. R ) ) ) ) } ) $=
    wph vz c2 cR cmul co cR cneg c2 cR cmul co caddc co cT cR cneg cR cneg wph
      cR wph cR rmrtsqside.1 rpred renegcld wph cR wph cR rmrtsqside.1 rpred
      renegcld wph c2 cR c2 crp wcel wph 2rp a1i rmrtsqside.1 rpmulcld wph cR
      cneg c2 cR cmul co caddc co cR cneg cR cneg c2 cR cmul co caddc co cicc
      co wcel cR cneg c2 cR cmul co caddc co cr wcel cR cneg cR cneg c2 cR
      cmul co caddc co cle wbr cR cneg c2 cR cmul co caddc co cR cneg c2 cR
      cmul co caddc co cle wbr w3a wph cR cneg c2 cR cmul co caddc co cr wcel
      cR cneg cR cneg c2 cR cmul co caddc co cle wbr cR cneg c2 cR cmul co
      caddc co cR cneg c2 cR cmul co caddc co cle wbr wph cR cneg c2 cR cmul
      co wph cR wph cR rmrtsqside.1 rpred renegcld wph c2 cR cmul co wph c2 cR
      c2 crp wcel wph 2rp a1i rmrtsqside.1 rpmulcld rpred readdcld wph cc0 c2
      cR cmul co cle wbr cR cneg cR cneg c2 cR cmul co caddc co cle wbr wph c2
      cR cmul co wph c2 cR c2 crp wcel wph 2rp a1i rmrtsqside.1 rpmulcld
      rpge0d wph cR cneg c2 cR cmul co wph cR wph cR rmrtsqside.1 rpred
      renegcld wph c2 cR cmul co wph c2 cR c2 crp wcel wph 2rp a1i
      rmrtsqside.1 rpmulcld rpred addge01d mpbid wph cR cneg c2 cR cmul co
      caddc co wph cR cneg c2 cR cmul co wph cR wph cR rmrtsqside.1 rpred
      renegcld wph c2 cR cmul co wph c2 cR c2 crp wcel wph 2rp a1i
      rmrtsqside.1 rpmulcld rpred readdcld leidd 3jca wph cR cneg cr wcel cR
      cneg c2 cR cmul co caddc co cr wcel cR cneg c2 cR cmul co caddc co cR
      cneg cR cneg c2 cR cmul co caddc co cicc co wcel cR cneg c2 cR cmul co
      caddc co cr wcel cR cneg cR cneg c2 cR cmul co caddc co cle wbr cR cneg
      c2 cR cmul co caddc co cR cneg c2 cR cmul co caddc co cle wbr w3a wb wph
      cR wph cR rmrtsqside.1 rpred renegcld wph cR cneg c2 cR cmul co wph cR
      wph cR rmrtsqside.1 rpred renegcld wph c2 cR cmul co wph c2 cR c2 crp
      wcel wph 2rp a1i rmrtsqside.1 rpmulcld rpred readdcld cR cneg cR cneg c2
      cR cmul co caddc co cR cneg c2 cR cmul co caddc co elicc2 syl2anc mpbird
      rmrtsqside.2 rmrtsqpt $.
  $( The modulus along the right edge lies between the radius and the side
    length. $)
  rmrtsqside3 $p |- ( ph -> ( R <_ ( abs ` ( ( -u R + ( 2 x. R ) ) + ( _i x. T
    ) ) ) /\ ( abs ` ( ( -u R + ( 2 x. R ) ) + ( _i x. T ) ) ) <_ ( 2 x. R ) )
    ) $=
    wph cR cR cneg c2 cR cmul co caddc co ci cT cmul co caddc co cabs cfv cle
      wbr cR cneg c2 cR cmul co caddc co ci cT cmul co caddc co cabs cfv c2 cR
      cmul co cle wbr wph cR cneg c2 cR cmul co caddc co cabs cfv cR cR cneg
      c2 cR cmul co caddc co ci cT cmul co caddc co cabs cfv cle wph cR cneg
      c2 cR cmul co caddc co cabs cfv cR cabs cfv cR wph cR cneg c2 cR cmul co
      caddc co cR cabs wph cR rmrtsqside.1 rmrtcenter fveq2d wph cR wph cR
      rmrtsqside.1 rpred wph cR rmrtsqside.1 rpge0d absidd eqtrd wph cR cneg
      c2 cR cmul co caddc co cT wph cR cneg c2 cR cmul co wph cR wph cR
      rmrtsqside.1 rpred renegcld wph c2 cR cmul co wph c2 cR c2 crp wcel wph
      2rp a1i rmrtsqside.1 rpmulcld rpred readdcld wph cT cr wcel cR cneg cT
      cle wbr cT cR cneg c2 cR cmul co caddc co cle wbr wph cT cR cneg cR cneg
      c2 cR cmul co caddc co cicc co wcel cT cr wcel cR cneg cT cle wbr cT cR
      cneg c2 cR cmul co caddc co cle wbr w3a rmrtsqside.2 wph cR cneg cr wcel
      cR cneg c2 cR cmul co caddc co cr wcel cT cR cneg cR cneg c2 cR cmul co
      caddc co cicc co wcel cT cr wcel cR cneg cT cle wbr cT cR cneg c2 cR
      cmul co caddc co cle wbr w3a wb wph cR wph cR rmrtsqside.1 rpred
      renegcld wph cR cneg c2 cR cmul co wph cR wph cR rmrtsqside.1 rpred
      renegcld wph c2 cR cmul co wph c2 cR c2 crp wcel wph 2rp a1i
      rmrtsqside.1 rpmulcld rpred readdcld cR cneg cR cneg c2 cR cmul co caddc
      co cT elicc2 syl2anc mpbid simp1d rmrtpointx eqbrtrrd wph vz cR cneg c2
      cR cmul co caddc co ci cT cmul co caddc co cR rmrtsqside.1 wph vz cR cT
      rmrtsqside.1 rmrtsqside.2 rmrtsqbound3 rmrtsqabs jca $.
  $( The left edge belongs to the centered square. $)
  rmrtsqbound4 $p |- ( ph -> ( -u R + ( _i x. T ) ) e. { z e. CC | ( ( Re ` z
    ) e. ( -u R [,] ( -u R + ( 2 x. R ) ) ) /\ ( Im ` z ) e. ( -u R [,] ( -u R
    + ( 2 x. R ) ) ) ) } ) $=
    wph vz c2 cR cmul co cR cneg cT cR cneg cR cneg wph cR wph cR rmrtsqside.1
      rpred renegcld wph cR wph cR rmrtsqside.1 rpred renegcld wph c2 cR c2
      crp wcel wph 2rp a1i rmrtsqside.1 rpmulcld wph cR cneg cR cneg cR cneg
      c2 cR cmul co caddc co cicc co wcel cR cneg cr wcel cR cneg cR cneg cle
      wbr cR cneg cR cneg c2 cR cmul co caddc co cle wbr w3a wph cR cneg cr
      wcel cR cneg cR cneg cle wbr cR cneg cR cneg c2 cR cmul co caddc co cle
      wbr wph cR wph cR rmrtsqside.1 rpred renegcld wph cR cneg wph cR wph cR
      rmrtsqside.1 rpred renegcld leidd wph cc0 c2 cR cmul co cle wbr cR cneg
      cR cneg c2 cR cmul co caddc co cle wbr wph c2 cR cmul co wph c2 cR c2
      crp wcel wph 2rp a1i rmrtsqside.1 rpmulcld rpge0d wph cR cneg c2 cR cmul
      co wph cR wph cR rmrtsqside.1 rpred renegcld wph c2 cR cmul co wph c2 cR
      c2 crp wcel wph 2rp a1i rmrtsqside.1 rpmulcld rpred addge01d mpbid 3jca
      wph cR cneg cr wcel cR cneg c2 cR cmul co caddc co cr wcel cR cneg cR
      cneg cR cneg c2 cR cmul co caddc co cicc co wcel cR cneg cr wcel cR cneg
      cR cneg cle wbr cR cneg cR cneg c2 cR cmul co caddc co cle wbr w3a wb
      wph cR wph cR rmrtsqside.1 rpred renegcld wph cR cneg c2 cR cmul co wph
      cR wph cR rmrtsqside.1 rpred renegcld wph c2 cR cmul co wph c2 cR c2 crp
      wcel wph 2rp a1i rmrtsqside.1 rpmulcld rpred readdcld cR cneg cR cneg c2
      cR cmul co caddc co cR cneg elicc2 syl2anc mpbird rmrtsqside.2 rmrtsqpt
      $.
  $( The modulus along the left edge lies between the radius and the side
    length. $)
  rmrtsqside4 $p |- ( ph -> ( R <_ ( abs ` ( -u R + ( _i x. T ) ) ) /\ ( abs `
    ( -u R + ( _i x. T ) ) ) <_ ( 2 x. R ) ) ) $=
    wph cR cR cneg ci cT cmul co caddc co cabs cfv cle wbr cR cneg ci cT cmul
      co caddc co cabs cfv c2 cR cmul co cle wbr wph cR cneg cabs cfv cR cR
      cneg ci cT cmul co caddc co cabs cfv cle wph cR cneg cabs cfv cR cabs
      cfv cR wph cR wph cR wph cR rmrtsqside.1 rpred recnd absnegd wph cR wph
      cR rmrtsqside.1 rpred wph cR rmrtsqside.1 rpge0d absidd eqtrd wph cR
      cneg cT wph cR wph cR rmrtsqside.1 rpred renegcld wph cT cr wcel cR cneg
      cT cle wbr cT cR cneg c2 cR cmul co caddc co cle wbr wph cT cR cneg cR
      cneg c2 cR cmul co caddc co cicc co wcel cT cr wcel cR cneg cT cle wbr
      cT cR cneg c2 cR cmul co caddc co cle wbr w3a rmrtsqside.2 wph cR cneg
      cr wcel cR cneg c2 cR cmul co caddc co cr wcel cT cR cneg cR cneg c2 cR
      cmul co caddc co cicc co wcel cT cr wcel cR cneg cT cle wbr cT cR cneg
      c2 cR cmul co caddc co cle wbr w3a wb wph cR wph cR rmrtsqside.1 rpred
      renegcld wph cR cneg c2 cR cmul co wph cR wph cR rmrtsqside.1 rpred
      renegcld wph c2 cR cmul co wph c2 cR c2 crp wcel wph 2rp a1i
      rmrtsqside.1 rpmulcld rpred readdcld cR cneg cR cneg c2 cR cmul co caddc
      co cT elicc2 syl2anc mpbid simp1d rmrtpointx eqbrtrrd wph vz cR cneg ci
      cT cmul co caddc co cR rmrtsqside.1 wph vz cR cT rmrtsqside.1
      rmrtsqside.2 rmrtsqbound4 rmrtsqabs jca $.
$}

${
  $d ph t $.
  $d R t $.
  rmrtalong.1 $e |- ( ph -> R e. RR+ ) $.
  $( Uniform lower bound for the modulus on the bottom edge. $)
  rmrtalong1 $p |- ( ph -> A. t e. ( -u R [,] ( -u R + ( 2 x. R ) ) ) R <_ (
    abs ` ( t + ( _i x. -u R ) ) ) ) $=
    wph cR vt cv ci cR cneg cmul co caddc co cabs cfv cle wbr vt cR cneg cR
      cneg c2 cR cmul co caddc co cicc co wph vt cv cR cneg cR cneg c2 cR cmul
      co caddc co cicc co wcel wa cR vt cv ci cR cneg cmul co caddc co cabs
      cfv cle wbr vt cv ci cR cneg cmul co caddc co cabs cfv c2 cR cmul co cle
      wbr wph vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel wa cR
      vt cv wph cR crp wcel vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc
      co wcel rmrtalong.1 adantr wph vt cv cR cneg cR cneg c2 cR cmul co caddc
      co cicc co wcel simpr rmrtsqside1 simpld ralrimiva $.
  $( Uniform upper bound for the modulus on the bottom edge. $)
  rmrtalongup1 $p |- ( ph -> A. t e. ( -u R [,] ( -u R + ( 2 x. R ) ) ) ( abs
    ` ( t + ( _i x. -u R ) ) ) <_ ( 2 x. R ) ) $=
    wph vt cv ci cR cneg cmul co caddc co cabs cfv c2 cR cmul co cle wbr vt cR
      cneg cR cneg c2 cR cmul co caddc co cicc co wph vt cv cR cneg cR cneg c2
      cR cmul co caddc co cicc co wcel wa cR vt cv ci cR cneg cmul co caddc co
      cabs cfv cle wbr vt cv ci cR cneg cmul co caddc co cabs cfv c2 cR cmul
      co cle wbr wph vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel
      wa cR vt cv wph cR crp wcel vt cv cR cneg cR cneg c2 cR cmul co caddc co
      cicc co wcel rmrtalong.1 adantr wph vt cv cR cneg cR cneg c2 cR cmul co
      caddc co cicc co wcel simpr rmrtsqside1 simprd ralrimiva $.
  $( Uniform lower bound for the modulus on the top edge. $)
  rmrtalong2 $p |- ( ph -> A. t e. ( -u R [,] ( -u R + ( 2 x. R ) ) ) R <_ (
    abs ` ( t + ( _i x. ( -u R + ( 2 x. R ) ) ) ) ) ) $=
    wph cR vt cv ci cR cneg c2 cR cmul co caddc co cmul co caddc co cabs cfv
      cle wbr vt cR cneg cR cneg c2 cR cmul co caddc co cicc co wph vt cv cR
      cneg cR cneg c2 cR cmul co caddc co cicc co wcel wa cR vt cv ci cR cneg
      c2 cR cmul co caddc co cmul co caddc co cabs cfv cle wbr vt cv ci cR
      cneg c2 cR cmul co caddc co cmul co caddc co cabs cfv c2 cR cmul co cle
      wbr wph vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel wa cR
      vt cv wph cR crp wcel vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc
      co wcel rmrtalong.1 adantr wph vt cv cR cneg cR cneg c2 cR cmul co caddc
      co cicc co wcel simpr rmrtsqside2 simpld ralrimiva $.
  $( Uniform upper bound for the modulus on the top edge. $)
  rmrtalongup2 $p |- ( ph -> A. t e. ( -u R [,] ( -u R + ( 2 x. R ) ) ) ( abs
    ` ( t + ( _i x. ( -u R + ( 2 x. R ) ) ) ) ) <_ ( 2 x. R ) ) $=
    wph vt cv ci cR cneg c2 cR cmul co caddc co cmul co caddc co cabs cfv c2
      cR cmul co cle wbr vt cR cneg cR cneg c2 cR cmul co caddc co cicc co wph
      vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel wa cR vt cv ci
      cR cneg c2 cR cmul co caddc co cmul co caddc co cabs cfv cle wbr vt cv
      ci cR cneg c2 cR cmul co caddc co cmul co caddc co cabs cfv c2 cR cmul
      co cle wbr wph vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel
      wa cR vt cv wph cR crp wcel vt cv cR cneg cR cneg c2 cR cmul co caddc co
      cicc co wcel rmrtalong.1 adantr wph vt cv cR cneg cR cneg c2 cR cmul co
      caddc co cicc co wcel simpr rmrtsqside2 simprd ralrimiva $.
  $( Uniform lower bound for the modulus on the right edge. $)
  rmrtalong3 $p |- ( ph -> A. t e. ( -u R [,] ( -u R + ( 2 x. R ) ) ) R <_ (
    abs ` ( ( -u R + ( 2 x. R ) ) + ( _i x. t ) ) ) ) $=
    wph cR cR cneg c2 cR cmul co caddc co ci vt cv cmul co caddc co cabs cfv
      cle wbr vt cR cneg cR cneg c2 cR cmul co caddc co cicc co wph vt cv cR
      cneg cR cneg c2 cR cmul co caddc co cicc co wcel wa cR cR cneg c2 cR
      cmul co caddc co ci vt cv cmul co caddc co cabs cfv cle wbr cR cneg c2
      cR cmul co caddc co ci vt cv cmul co caddc co cabs cfv c2 cR cmul co cle
      wbr wph vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel wa cR
      vt cv wph cR crp wcel vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc
      co wcel rmrtalong.1 adantr wph vt cv cR cneg cR cneg c2 cR cmul co caddc
      co cicc co wcel simpr rmrtsqside3 simpld ralrimiva $.
  $( Uniform upper bound for the modulus on the right edge. $)
  rmrtalongup3 $p |- ( ph -> A. t e. ( -u R [,] ( -u R + ( 2 x. R ) ) ) ( abs
    ` ( ( -u R + ( 2 x. R ) ) + ( _i x. t ) ) ) <_ ( 2 x. R ) ) $=
    wph cR cneg c2 cR cmul co caddc co ci vt cv cmul co caddc co cabs cfv c2
      cR cmul co cle wbr vt cR cneg cR cneg c2 cR cmul co caddc co cicc co wph
      vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel wa cR cR cneg
      c2 cR cmul co caddc co ci vt cv cmul co caddc co cabs cfv cle wbr cR
      cneg c2 cR cmul co caddc co ci vt cv cmul co caddc co cabs cfv c2 cR
      cmul co cle wbr wph vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc co
      wcel wa cR vt cv wph cR crp wcel vt cv cR cneg cR cneg c2 cR cmul co
      caddc co cicc co wcel rmrtalong.1 adantr wph vt cv cR cneg cR cneg c2 cR
      cmul co caddc co cicc co wcel simpr rmrtsqside3 simprd ralrimiva $.
  $( Uniform lower bound for the modulus on the left edge. $)
  rmrtalong4 $p |- ( ph -> A. t e. ( -u R [,] ( -u R + ( 2 x. R ) ) ) R <_ (
    abs ` ( -u R + ( _i x. t ) ) ) ) $=
    wph cR cR cneg ci vt cv cmul co caddc co cabs cfv cle wbr vt cR cneg cR
      cneg c2 cR cmul co caddc co cicc co wph vt cv cR cneg cR cneg c2 cR cmul
      co caddc co cicc co wcel wa cR cR cneg ci vt cv cmul co caddc co cabs
      cfv cle wbr cR cneg ci vt cv cmul co caddc co cabs cfv c2 cR cmul co cle
      wbr wph vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel wa cR
      vt cv wph cR crp wcel vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc
      co wcel rmrtalong.1 adantr wph vt cv cR cneg cR cneg c2 cR cmul co caddc
      co cicc co wcel simpr rmrtsqside4 simpld ralrimiva $.
  $( Uniform upper bound for the modulus on the left edge. $)
  rmrtalongup4 $p |- ( ph -> A. t e. ( -u R [,] ( -u R + ( 2 x. R ) ) ) ( abs
    ` ( -u R + ( _i x. t ) ) ) <_ ( 2 x. R ) ) $=
    wph cR cneg ci vt cv cmul co caddc co cabs cfv c2 cR cmul co cle wbr vt cR
      cneg cR cneg c2 cR cmul co caddc co cicc co wph vt cv cR cneg cR cneg c2
      cR cmul co caddc co cicc co wcel wa cR cR cneg ci vt cv cmul co caddc co
      cabs cfv cle wbr cR cneg ci vt cv cmul co caddc co cabs cfv c2 cR cmul
      co cle wbr wph vt cv cR cneg cR cneg c2 cR cmul co caddc co cicc co wcel
      wa cR vt cv wph cR crp wcel vt cv cR cneg cR cneg c2 cR cmul co caddc co
      cicc co wcel rmrtalong.1 adantr wph vt cv cR cneg cR cneg c2 cR cmul co
      caddc co cicc co wcel simpr rmrtsqside4 simprd ralrimiva $.
$}

${
  $d z t $.
  $( The bottom edge of the centered square of side length one lies in the
    punctured open disk. $)
  rmrtinside1 $p |- A. t e. ( -u ( 1 / 2 ) [,] ( -u ( 1 / 2 ) + ( 2 x. ( 1 / 2
    ) ) ) ) ( t + ( _i x. -u ( 1 / 2 ) ) ) e. ( ( 0 ( ball ` ( abs o. - ) ) 1
    ) \ { 0 } ) $=
    vt cv ci c1 c2 cdiv co cneg cmul co caddc co cc0 c1 cabs cmin ccom cbl cfv
      co cc0 csn cdif wcel vt c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2
      cdiv co cmul co caddc co cicc co vt cv c1 c2 cdiv co cneg c1 c2 cdiv co
      cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel vt cv ci c1 c2 cdiv
      co cneg cmul co caddc co cc0 c1 cabs cmin ccom cbl cfv co cc0 vt cv c1
      c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co
      cicc co wcel vz vt cv ci c1 c2 cdiv co cneg cmul co caddc co vt cv c1 c2
      cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cicc
      co wcel vz c1 c2 cdiv co vt cv vt cv c1 c2 cdiv co cneg c1 c2 cdiv co
      cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel c1 c1 crp wcel vt cv
      c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co
      cicc co wcel 1rp a1i rphalfcld vt cv c1 c2 cdiv co cneg c1 c2 cdiv co
      cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel id rmrtsqbound1
      rmrtsqunitpt vt cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv
      co cmul co caddc co cicc co wcel vt cv ci c1 c2 cdiv co cneg cmul co
      caddc co cc0 wne cc0 vt cv ci c1 c2 cdiv co cneg cmul co caddc co cabs
      cfv clt wbr vt cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co
      cmul co caddc co cicc co wcel cc0 c1 c2 cdiv co vt cv ci c1 c2 cdiv co
      cneg cmul co caddc co cabs cfv vt cv c1 c2 cdiv co cneg c1 c2 cdiv co
      cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel 0red c1 c2 cdiv co
      cr wcel vt cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co
      cmul co caddc co cicc co wcel halfre a1i vt cv c1 c2 cdiv co cneg c1 c2
      cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel vt cv ci c1
      c2 cdiv co cneg cmul co caddc co vt cv c1 c2 cdiv co cneg c1 c2 cdiv co
      cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel cc0 c1 cabs cmin
      ccom cbl cfv co cc vt cv ci c1 c2 cdiv co cneg cmul co caddc co cc0 c1
      cabs cmin ccom cbl cfv co cc wss vt cv c1 c2 cdiv co cneg c1 c2 cdiv co
      cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel rmdkbss a1i vt cv c1
      c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co
      cicc co wcel vz vt cv ci c1 c2 cdiv co cneg cmul co caddc co vt cv c1 c2
      cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cicc
      co wcel vz c1 c2 cdiv co vt cv vt cv c1 c2 cdiv co cneg c1 c2 cdiv co
      cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel c1 c1 crp wcel vt cv
      c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co
      cicc co wcel 1rp a1i rphalfcld vt cv c1 c2 cdiv co cneg c1 c2 cdiv co
      cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel id rmrtsqbound1
      rmrtsqunitpt sseldd abscld vt cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg
      c2 c1 c2 cdiv co cmul co caddc co cicc co wcel c1 c2 cdiv co vt cv c1 c2
      cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cicc
      co wcel c1 c1 crp wcel vt cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1
      c2 cdiv co cmul co caddc co cicc co wcel 1rp a1i rphalfcld rpgt0d vt cv
      c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co
      cicc co wcel c1 c2 cdiv co vt cv ci c1 c2 cdiv co cneg cmul co caddc co
      cabs cfv cle wbr vt cv ci c1 c2 cdiv co cneg cmul co caddc co cabs cfv
      c2 c1 c2 cdiv co cmul co cle wbr vt cv c1 c2 cdiv co cneg c1 c2 cdiv co
      cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel c1 c2 cdiv co vt cv
      vt cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co
      caddc co cicc co wcel c1 c1 crp wcel vt cv c1 c2 cdiv co cneg c1 c2 cdiv
      co cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel 1rp a1i rphalfcld
      vt cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co
      caddc co cicc co wcel id rmrtsqside1 simpld ltletrd vt cv c1 c2 cdiv co
      cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel
      vt cv ci c1 c2 cdiv co cneg cmul co caddc co cc wcel vt cv ci c1 c2 cdiv
      co cneg cmul co caddc co cc0 wne cc0 vt cv ci c1 c2 cdiv co cneg cmul co
      caddc co cabs cfv clt wbr wb vt cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg
      c2 c1 c2 cdiv co cmul co caddc co cicc co wcel cc0 c1 cabs cmin ccom cbl
      cfv co cc vt cv ci c1 c2 cdiv co cneg cmul co caddc co cc0 c1 cabs cmin
      ccom cbl cfv co cc wss vt cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1
      c2 cdiv co cmul co caddc co cicc co wcel rmdkbss a1i vt cv c1 c2 cdiv co
      cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel
      vz vt cv ci c1 c2 cdiv co cneg cmul co caddc co vt cv c1 c2 cdiv co cneg
      c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel vz c1
      c2 cdiv co vt cv vt cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2
      cdiv co cmul co caddc co cicc co wcel c1 c1 crp wcel vt cv c1 c2 cdiv co
      cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel
      1rp a1i rphalfcld vt cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2
      cdiv co cmul co caddc co cicc co wcel id rmrtsqbound1 rmrtsqunitpt
      sseldd vt cv ci c1 c2 cdiv co cneg cmul co caddc co absgt0 syl mpbird
      eldifsnd rgen $.
  $( The top edge of the centered square of side length one lies in the
    punctured open disk. $)
  rmrtinside2 $p |- A. t e. ( -u ( 1 / 2 ) [,] ( -u ( 1 / 2 ) + ( 2 x. ( 1 / 2
    ) ) ) ) ( t + ( _i x. ( -u ( 1 / 2 ) + ( 2 x. ( 1 / 2 ) ) ) ) ) e. ( ( 0 (
    ball ` ( abs o. - ) ) 1 ) \ { 0 } ) $=
    vt cv ci c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cmul co
      caddc co cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wcel vt c1 c2
      cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cicc
      co vt cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co
      caddc co cicc co wcel vt cv ci c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul
      co caddc co cmul co caddc co cc0 c1 cabs cmin ccom cbl cfv co cc0 vt cv
      c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co
      cicc co wcel vz vt cv ci c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co
      caddc co cmul co caddc co vt cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2
      c1 c2 cdiv co cmul co caddc co cicc co wcel vz c1 c2 cdiv co vt cv vt cv
      c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co
      cicc co wcel c1 c1 crp wcel vt cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg
      c2 c1 c2 cdiv co cmul co caddc co cicc co wcel 1rp a1i rphalfcld vt cv
      c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co
      cicc co wcel id rmrtsqbound2 rmrtsqunitpt vt cv c1 c2 cdiv co cneg c1 c2
      cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel vt cv ci c1
      c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cmul co caddc co cc0
      wne cc0 vt cv ci c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co
      cmul co caddc co cabs cfv clt wbr vt cv c1 c2 cdiv co cneg c1 c2 cdiv co
      cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel cc0 c1 c2 cdiv co vt
      cv ci c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cmul co caddc
      co cabs cfv vt cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co
      cmul co caddc co cicc co wcel 0red c1 c2 cdiv co cr wcel vt cv c1 c2
      cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cicc
      co wcel halfre a1i vt cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2
      cdiv co cmul co caddc co cicc co wcel vt cv ci c1 c2 cdiv co cneg c2 c1
      c2 cdiv co cmul co caddc co cmul co caddc co vt cv c1 c2 cdiv co cneg c1
      c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel cc0 c1
      cabs cmin ccom cbl cfv co cc vt cv ci c1 c2 cdiv co cneg c2 c1 c2 cdiv
      co cmul co caddc co cmul co caddc co cc0 c1 cabs cmin ccom cbl cfv co cc
      wss vt cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co
      caddc co cicc co wcel rmdkbss a1i vt cv c1 c2 cdiv co cneg c1 c2 cdiv co
      cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel vz vt cv ci c1 c2
      cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cmul co caddc co vt cv c1
      c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co
      cicc co wcel vz c1 c2 cdiv co vt cv vt cv c1 c2 cdiv co cneg c1 c2 cdiv
      co cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel c1 c1 crp wcel vt
      cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc
      co cicc co wcel 1rp a1i rphalfcld vt cv c1 c2 cdiv co cneg c1 c2 cdiv co
      cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel id rmrtsqbound2
      rmrtsqunitpt sseldd abscld vt cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg
      c2 c1 c2 cdiv co cmul co caddc co cicc co wcel c1 c2 cdiv co vt cv c1 c2
      cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cicc
      co wcel c1 c1 crp wcel vt cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1
      c2 cdiv co cmul co caddc co cicc co wcel 1rp a1i rphalfcld rpgt0d vt cv
      c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co
      cicc co wcel c1 c2 cdiv co vt cv ci c1 c2 cdiv co cneg c2 c1 c2 cdiv co
      cmul co caddc co cmul co caddc co cabs cfv cle wbr vt cv ci c1 c2 cdiv
      co cneg c2 c1 c2 cdiv co cmul co caddc co cmul co caddc co cabs cfv c2
      c1 c2 cdiv co cmul co cle wbr vt cv c1 c2 cdiv co cneg c1 c2 cdiv co
      cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel c1 c2 cdiv co vt cv
      vt cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co
      caddc co cicc co wcel c1 c1 crp wcel vt cv c1 c2 cdiv co cneg c1 c2 cdiv
      co cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel 1rp a1i rphalfcld
      vt cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co
      caddc co cicc co wcel id rmrtsqside2 simpld ltletrd vt cv c1 c2 cdiv co
      cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel
      vt cv ci c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cmul co
      caddc co cc wcel vt cv ci c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co
      caddc co cmul co caddc co cc0 wne cc0 vt cv ci c1 c2 cdiv co cneg c2 c1
      c2 cdiv co cmul co caddc co cmul co caddc co cabs cfv clt wbr wb vt cv
      c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co
      cicc co wcel cc0 c1 cabs cmin ccom cbl cfv co cc vt cv ci c1 c2 cdiv co
      cneg c2 c1 c2 cdiv co cmul co caddc co cmul co caddc co cc0 c1 cabs cmin
      ccom cbl cfv co cc wss vt cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1
      c2 cdiv co cmul co caddc co cicc co wcel rmdkbss a1i vt cv c1 c2 cdiv co
      cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel
      vz vt cv ci c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cmul co
      caddc co vt cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co
      cmul co caddc co cicc co wcel vz c1 c2 cdiv co vt cv vt cv c1 c2 cdiv co
      cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel
      c1 c1 crp wcel vt cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv
      co cmul co caddc co cicc co wcel 1rp a1i rphalfcld vt cv c1 c2 cdiv co
      cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel
      id rmrtsqbound2 rmrtsqunitpt sseldd vt cv ci c1 c2 cdiv co cneg c2 c1 c2
      cdiv co cmul co caddc co cmul co caddc co absgt0 syl mpbird eldifsnd
      rgen $.
  $( The right edge of the centered square of side length one lies in the
    punctured open disk. $)
  rmrtinside3 $p |- A. t e. ( -u ( 1 / 2 ) [,] ( -u ( 1 / 2 ) + ( 2 x. ( 1 / 2
    ) ) ) ) ( ( -u ( 1 / 2 ) + ( 2 x. ( 1 / 2 ) ) ) + ( _i x. t ) ) e. ( ( 0 (
    ball ` ( abs o. - ) ) 1 ) \ { 0 } ) $=
    c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co ci vt cv cmul co
      caddc co cc0 c1 cabs cmin ccom cbl cfv co cc0 csn cdif wcel vt c1 c2
      cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cicc
      co vt cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co
      caddc co cicc co wcel c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc
      co ci vt cv cmul co caddc co cc0 c1 cabs cmin ccom cbl cfv co cc0 vt cv
      c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co
      cicc co wcel vz c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co ci
      vt cv cmul co caddc co vt cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1
      c2 cdiv co cmul co caddc co cicc co wcel vz c1 c2 cdiv co vt cv vt cv c1
      c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co
      cicc co wcel c1 c1 crp wcel vt cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg
      c2 c1 c2 cdiv co cmul co caddc co cicc co wcel 1rp a1i rphalfcld vt cv
      c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co
      cicc co wcel id rmrtsqbound3 rmrtsqunitpt vt cv c1 c2 cdiv co cneg c1 c2
      cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel c1 c2 cdiv
      co cneg c2 c1 c2 cdiv co cmul co caddc co ci vt cv cmul co caddc co cc0
      wne cc0 c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co ci vt cv
      cmul co caddc co cabs cfv clt wbr vt cv c1 c2 cdiv co cneg c1 c2 cdiv co
      cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel cc0 c1 c2 cdiv co c1
      c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co ci vt cv cmul co caddc
      co cabs cfv vt cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co
      cmul co caddc co cicc co wcel 0red c1 c2 cdiv co cr wcel vt cv c1 c2
      cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cicc
      co wcel halfre a1i vt cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2
      cdiv co cmul co caddc co cicc co wcel c1 c2 cdiv co cneg c2 c1 c2 cdiv
      co cmul co caddc co ci vt cv cmul co caddc co vt cv c1 c2 cdiv co cneg
      c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel cc0 c1
      cabs cmin ccom cbl cfv co cc c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co
      caddc co ci vt cv cmul co caddc co cc0 c1 cabs cmin ccom cbl cfv co cc
      wss vt cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co
      caddc co cicc co wcel rmdkbss a1i vt cv c1 c2 cdiv co cneg c1 c2 cdiv co
      cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel vz c1 c2 cdiv co
      cneg c2 c1 c2 cdiv co cmul co caddc co ci vt cv cmul co caddc co vt cv
      c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co
      cicc co wcel vz c1 c2 cdiv co vt cv vt cv c1 c2 cdiv co cneg c1 c2 cdiv
      co cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel c1 c1 crp wcel vt
      cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc
      co cicc co wcel 1rp a1i rphalfcld vt cv c1 c2 cdiv co cneg c1 c2 cdiv co
      cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel id rmrtsqbound3
      rmrtsqunitpt sseldd abscld vt cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg
      c2 c1 c2 cdiv co cmul co caddc co cicc co wcel c1 c2 cdiv co vt cv c1 c2
      cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cicc
      co wcel c1 c1 crp wcel vt cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1
      c2 cdiv co cmul co caddc co cicc co wcel 1rp a1i rphalfcld rpgt0d vt cv
      c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co
      cicc co wcel c1 c2 cdiv co c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co
      caddc co ci vt cv cmul co caddc co cabs cfv cle wbr c1 c2 cdiv co cneg
      c2 c1 c2 cdiv co cmul co caddc co ci vt cv cmul co caddc co cabs cfv c2
      c1 c2 cdiv co cmul co cle wbr vt cv c1 c2 cdiv co cneg c1 c2 cdiv co
      cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel c1 c2 cdiv co vt cv
      vt cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co
      caddc co cicc co wcel c1 c1 crp wcel vt cv c1 c2 cdiv co cneg c1 c2 cdiv
      co cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel 1rp a1i rphalfcld
      vt cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co
      caddc co cicc co wcel id rmrtsqside3 simpld ltletrd vt cv c1 c2 cdiv co
      cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel
      c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co ci vt cv cmul co
      caddc co cc wcel c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co ci
      vt cv cmul co caddc co cc0 wne cc0 c1 c2 cdiv co cneg c2 c1 c2 cdiv co
      cmul co caddc co ci vt cv cmul co caddc co cabs cfv clt wbr wb vt cv c1
      c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co
      cicc co wcel cc0 c1 cabs cmin ccom cbl cfv co cc c1 c2 cdiv co cneg c2
      c1 c2 cdiv co cmul co caddc co ci vt cv cmul co caddc co cc0 c1 cabs
      cmin ccom cbl cfv co cc wss vt cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg
      c2 c1 c2 cdiv co cmul co caddc co cicc co wcel rmdkbss a1i vt cv c1 c2
      cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cicc
      co wcel vz c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co ci vt cv
      cmul co caddc co vt cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2
      cdiv co cmul co caddc co cicc co wcel vz c1 c2 cdiv co vt cv vt cv c1 c2
      cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cicc
      co wcel c1 c1 crp wcel vt cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1
      c2 cdiv co cmul co caddc co cicc co wcel 1rp a1i rphalfcld vt cv c1 c2
      cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cicc
      co wcel id rmrtsqbound3 rmrtsqunitpt sseldd c1 c2 cdiv co cneg c2 c1 c2
      cdiv co cmul co caddc co ci vt cv cmul co caddc co absgt0 syl mpbird
      eldifsnd rgen $.
  $( The left edge of the centered square of side length one lies in the
    punctured open disk. $)
  rmrtinside4 $p |- A. t e. ( -u ( 1 / 2 ) [,] ( -u ( 1 / 2 ) + ( 2 x. ( 1 / 2
    ) ) ) ) ( -u ( 1 / 2 ) + ( _i x. t ) ) e. ( ( 0 ( ball ` ( abs o. - ) ) 1
    ) \ { 0 } ) $=
    c1 c2 cdiv co cneg ci vt cv cmul co caddc co cc0 c1 cabs cmin ccom cbl cfv
      co cc0 csn cdif wcel vt c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2
      cdiv co cmul co caddc co cicc co vt cv c1 c2 cdiv co cneg c1 c2 cdiv co
      cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel c1 c2 cdiv co cneg
      ci vt cv cmul co caddc co cc0 c1 cabs cmin ccom cbl cfv co cc0 vt cv c1
      c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co
      cicc co wcel vz c1 c2 cdiv co cneg ci vt cv cmul co caddc co vt cv c1 c2
      cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cicc
      co wcel vz c1 c2 cdiv co vt cv vt cv c1 c2 cdiv co cneg c1 c2 cdiv co
      cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel c1 c1 crp wcel vt cv
      c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co
      cicc co wcel 1rp a1i rphalfcld vt cv c1 c2 cdiv co cneg c1 c2 cdiv co
      cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel id rmrtsqbound4
      rmrtsqunitpt vt cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv
      co cmul co caddc co cicc co wcel c1 c2 cdiv co cneg ci vt cv cmul co
      caddc co cc0 wne cc0 c1 c2 cdiv co cneg ci vt cv cmul co caddc co cabs
      cfv clt wbr vt cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co
      cmul co caddc co cicc co wcel cc0 c1 c2 cdiv co c1 c2 cdiv co cneg ci vt
      cv cmul co caddc co cabs cfv vt cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg
      c2 c1 c2 cdiv co cmul co caddc co cicc co wcel 0red c1 c2 cdiv co cr
      wcel vt cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul
      co caddc co cicc co wcel halfre a1i vt cv c1 c2 cdiv co cneg c1 c2 cdiv
      co cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel c1 c2 cdiv co
      cneg ci vt cv cmul co caddc co vt cv c1 c2 cdiv co cneg c1 c2 cdiv co
      cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel cc0 c1 cabs cmin
      ccom cbl cfv co cc c1 c2 cdiv co cneg ci vt cv cmul co caddc co cc0 c1
      cabs cmin ccom cbl cfv co cc wss vt cv c1 c2 cdiv co cneg c1 c2 cdiv co
      cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel rmdkbss a1i vt cv c1
      c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co
      cicc co wcel vz c1 c2 cdiv co cneg ci vt cv cmul co caddc co vt cv c1 c2
      cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cicc
      co wcel vz c1 c2 cdiv co vt cv vt cv c1 c2 cdiv co cneg c1 c2 cdiv co
      cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel c1 c1 crp wcel vt cv
      c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co
      cicc co wcel 1rp a1i rphalfcld vt cv c1 c2 cdiv co cneg c1 c2 cdiv co
      cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel id rmrtsqbound4
      rmrtsqunitpt sseldd abscld vt cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg
      c2 c1 c2 cdiv co cmul co caddc co cicc co wcel c1 c2 cdiv co vt cv c1 c2
      cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cicc
      co wcel c1 c1 crp wcel vt cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1
      c2 cdiv co cmul co caddc co cicc co wcel 1rp a1i rphalfcld rpgt0d vt cv
      c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co
      cicc co wcel c1 c2 cdiv co c1 c2 cdiv co cneg ci vt cv cmul co caddc co
      cabs cfv cle wbr c1 c2 cdiv co cneg ci vt cv cmul co caddc co cabs cfv
      c2 c1 c2 cdiv co cmul co cle wbr vt cv c1 c2 cdiv co cneg c1 c2 cdiv co
      cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel c1 c2 cdiv co vt cv
      vt cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co
      caddc co cicc co wcel c1 c1 crp wcel vt cv c1 c2 cdiv co cneg c1 c2 cdiv
      co cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel 1rp a1i rphalfcld
      vt cv c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co
      caddc co cicc co wcel id rmrtsqside4 simpld ltletrd vt cv c1 c2 cdiv co
      cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel
      c1 c2 cdiv co cneg ci vt cv cmul co caddc co cc wcel c1 c2 cdiv co cneg
      ci vt cv cmul co caddc co cc0 wne cc0 c1 c2 cdiv co cneg ci vt cv cmul
      co caddc co cabs cfv clt wbr wb vt cv c1 c2 cdiv co cneg c1 c2 cdiv co
      cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel cc0 c1 cabs cmin
      ccom cbl cfv co cc c1 c2 cdiv co cneg ci vt cv cmul co caddc co cc0 c1
      cabs cmin ccom cbl cfv co cc wss vt cv c1 c2 cdiv co cneg c1 c2 cdiv co
      cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel rmdkbss a1i vt cv c1
      c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co
      cicc co wcel vz c1 c2 cdiv co cneg ci vt cv cmul co caddc co vt cv c1 c2
      cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co cicc
      co wcel vz c1 c2 cdiv co vt cv vt cv c1 c2 cdiv co cneg c1 c2 cdiv co
      cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel c1 c1 crp wcel vt cv
      c1 c2 cdiv co cneg c1 c2 cdiv co cneg c2 c1 c2 cdiv co cmul co caddc co
      cicc co wcel 1rp a1i rphalfcld vt cv c1 c2 cdiv co cneg c1 c2 cdiv co
      cneg c2 c1 c2 cdiv co cmul co caddc co cicc co wcel id rmrtsqbound4
      rmrtsqunitpt sseldd c1 c2 cdiv co cneg ci vt cv cmul co caddc co absgt0
      syl mpbird eldifsnd rgen $.
$}

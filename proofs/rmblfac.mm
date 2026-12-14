${
  rmblpol.1 $e |- ( ph -> R e. CC ) $.
  rmblpol.2 $e |- ( ph -> S e. CC ) $.
  rmblpol.3 $e |- ( ph -> T e. CC ) $.
  rmblpol.4 $e |- ( ph -> Z e. CC ) $.
  rmblpol.5 $e |- ( ph -> ( S ^ 2 ) = R ) $.
  rmblpol.6 $e |- ( ph -> ( ( 1 + R ) x. T ) = ( 2 x. S ) ) $.
  $( Cleared numerator of the squared-disk transformation. The two linear
    factors follow from the difference of squares. $)
  rmblnum $p |- ( ph -> ( ( R x. ( ( 1 - ( S x. Z ) ) ^ 2 ) ) - ( ( S - Z ) ^
    2 ) ) = ( ( ( 1 + R ) x. ( 1 - R ) ) x. ( Z x. ( T - Z ) ) ) ) $=
    wph cR c1 cS cZ cmul co cmin co c2 cexp co cmul co cS cZ cmin co c2 cexp
      co cmin co cS cR cZ cmul co cmin co c2 cexp co cS cZ cmin co c2 cexp co
      cmin co c1 cR caddc co c1 cR cmin co cmul co cZ cT cZ cmin co cmul co
      cmul co wph cR c1 cS cZ cmul co cmin co c2 cexp co cmul co cS cR cZ cmul
      co cmin co c2 cexp co cS cZ cmin co c2 cexp co cmin wph cR c1 cS cZ cmul
      co cmin co c2 cexp co cmul co cS c1 cS cZ cmul co cmin co cmul co c2
      cexp co cS cR cZ cmul co cmin co c2 cexp co wph cR c1 cS cZ cmul co cmin
      co c2 cexp co cmul co cS c2 cexp co c1 cS cZ cmul co cmin co c2 cexp co
      cmul co cS c1 cS cZ cmul co cmin co cmul co c2 cexp co wph cS c2 cexp co
      c1 cS cZ cmul co cmin co c2 cexp co cmul co cR c1 cS cZ cmul co cmin co
      c2 cexp co cmul co wph cS c2 cexp co cR c1 cS cZ cmul co cmin co c2 cexp
      co cmul rmblpol.5 oveq1d eqcomd wph cS c1 cS cZ cmul co cmin co cmul co
      c2 cexp co cS c2 cexp co c1 cS cZ cmul co cmin co c2 cexp co cmul co wph
      cS c1 cS cZ cmul co cmin co rmblpol.2 wph c1 cS cZ cmul co wph 1cnd wph
      cS cZ rmblpol.2 rmblpol.4 mulcld subcld sqmuld eqcomd eqtrd wph cS c1 cS
      cZ cmul co cmin co cmul co cS cR cZ cmul co cmin co c2 cexp wph cS cS cZ
      cmul co cR cZ cmul co rmblpol.2 wph cS cZ rmblpol.2 rmblpol.4 mulcld wph
      cS cS cZ cmul co cmul co cS cS cmul co cZ cmul co cR cZ cmul co wph cS
      cS cmul co cZ cmul co cS cS cZ cmul co cmul co wph cS cS cZ rmblpol.2
      rmblpol.2 rmblpol.4 mulassd eqcomd wph cS cS cmul co cR cZ cmul wph cS
      cS cmul co cS c2 cexp co cR wph cS c2 cexp co cS cS cmul co wph cS
      rmblpol.2 sqvald eqcomd rmblpol.5 eqtrd oveq1d eqtrd mul1subeqd oveq1d
      eqtrd oveq1d wph cS cR cZ cmul co cmin co c2 cexp co cS cZ cmin co c2
      cexp co cmin co c1 cR caddc co c1 cR cmin co cmul co cT cZ cmin co cZ
      cmul co cmul co c1 cR caddc co c1 cR cmin co cmul co cZ cT cZ cmin co
      cmul co cmul co wph cS cR cZ cmul co cmin co c2 cexp co cS cZ cmin co c2
      cexp co cmin co c1 cR caddc co cT cZ cmin co cmul co c1 cR cmin co cZ
      cmul co cmul co c1 cR caddc co c1 cR cmin co cmul co cT cZ cmin co cZ
      cmul co cmul co wph cS cR cZ cmul co cmin co c2 cexp co cS cZ cmin co c2
      cexp co cmin co cS cR cZ cmul co cmin co cS cZ cmin co caddc co cS cR cZ
      cmul co cmin co cS cZ cmin co cmin co cmul co c1 cR caddc co cT cZ cmin
      co cmul co c1 cR cmin co cZ cmul co cmul co wph cS cR cZ cmul co cmin co
      cc wcel cS cZ cmin co cc wcel cS cR cZ cmul co cmin co c2 cexp co cS cZ
      cmin co c2 cexp co cmin co cS cR cZ cmul co cmin co cS cZ cmin co caddc
      co cS cR cZ cmul co cmin co cS cZ cmin co cmin co cmul co wceq wph cS cR
      cZ cmul co rmblpol.2 wph cR cZ rmblpol.1 rmblpol.4 mulcld subcld wph cS
      cZ rmblpol.2 rmblpol.4 subcld cS cR cZ cmul co cmin co cS cZ cmin co
      subsq syl2anc wph cS cR cZ cmul co cmin co cS cZ cmin co caddc co c1 cR
      caddc co cT cZ cmin co cmul co cS cR cZ cmul co cmin co cS cZ cmin co
      cmin co c1 cR cmin co cZ cmul co cmul wph cS cR cZ cmul co cmin co cS cZ
      cmin co caddc co c1 cR caddc co cT cmul co c1 cR caddc co cZ cmul co
      cmin co c1 cR caddc co cT cZ cmin co cmul co wph cS cR cZ cmul co cmin
      co cS cZ cmin co caddc co cS cS caddc co cR cZ cmul co cZ caddc co cmin
      co c1 cR caddc co cT cmul co c1 cR caddc co cZ cmul co cmin co wph cS cS
      caddc co cR cZ cmul co cZ caddc co cmin co cS cR cZ cmul co cmin co cS
      cZ cmin co caddc co wph cS cS cR cZ cmul co cZ rmblpol.2 rmblpol.2 wph
      cR cZ rmblpol.1 rmblpol.4 mulcld rmblpol.4 addsub4d eqcomd wph c1 cR
      caddc co cT cmul co c1 cR caddc co cZ cmul co cmin co cS cS caddc co cR
      cZ cmul co cZ caddc co cmin co wph c1 cR caddc co cT cmul co cS cS caddc
      co c1 cR caddc co cZ cmul co cR cZ cmul co cZ caddc co cmin wph c1 cR
      caddc co cT cmul co c2 cS cmul co cS cS caddc co rmblpol.6 wph cS
      rmblpol.2 2timesd eqtrd wph c1 cR caddc co cZ cmul co cZ cR cZ cmul co
      caddc co cR cZ cmul co cZ caddc co wph c1 cR caddc co cZ cmul co c1 cZ
      cmul co cR cZ cmul co caddc co cZ cR cZ cmul co caddc co wph c1 cR cZ
      wph 1cnd rmblpol.1 rmblpol.4 adddird wph c1 cZ cmul co cZ cR cZ cmul co
      caddc wph cZ rmblpol.4 mullidd oveq1d eqtrd wph cZ cR cZ cmul co
      rmblpol.4 wph cR cZ rmblpol.1 rmblpol.4 mulcld addcomd eqtrd oveq12d
      eqcomd eqtrd wph c1 cR caddc co cT cZ cmin co cmul co c1 cR caddc co cT
      cmul co c1 cR caddc co cZ cmul co cmin co wph c1 cR caddc co cT cZ wph
      c1 cR wph 1cnd rmblpol.1 addcld rmblpol.3 rmblpol.4 subdid eqcomd eqtrd
      wph cS cR cZ cmul co cmin co cS cZ cmin co cmin co c1 cZ cmul co cR cZ
      cmul co cmin co c1 cR cmin co cZ cmul co wph cS cR cZ cmul co cmin co cS
      cZ cmin co cmin co cZ cR cZ cmul co cmin co c1 cZ cmul co cR cZ cmul co
      cmin co wph cS cR cZ cmul co cZ rmblpol.2 wph cR cZ rmblpol.1 rmblpol.4
      mulcld rmblpol.4 nnncan1d wph c1 cZ cmul co cR cZ cmul co cmin co cZ cR
      cZ cmul co cmin co wph c1 cZ cmul co cZ cR cZ cmul co cmin wph cZ
      rmblpol.4 mullidd oveq1d eqcomd eqtrd wph c1 cR cmin co cZ cmul co c1 cZ
      cmul co cR cZ cmul co cmin co wph c1 cR cZ wph 1cnd rmblpol.1 rmblpol.4
      subdird eqcomd eqtrd oveq12d eqtrd wph c1 cR caddc co cT cZ cmin co c1
      cR cmin co cZ wph c1 cR wph 1cnd rmblpol.1 addcld wph cT cZ rmblpol.3
      rmblpol.4 subcld wph c1 cR wph 1cnd rmblpol.1 subcld rmblpol.4 mul4d
      eqtrd wph cT cZ cmin co cZ cmul co cZ cT cZ cmin co cmul co c1 cR caddc
      co c1 cR cmin co cmul co cmul wph cT cZ cmin co cZ wph cT cZ rmblpol.3
      rmblpol.4 subcld rmblpol.4 mulcomd oveq2d eqtrd eqtrd $.
  $( The denominator has the same common factor (1+R)(1-R) as the numerator.
    $)
  rmbldenom $p |- ( ph -> ( ( ( 1 - ( S x. Z ) ) ^ 2 ) - ( R x. ( ( S - Z ) ^
    2 ) ) ) = ( ( ( 1 + R ) x. ( 1 - R ) ) x. ( 1 - ( T x. Z ) ) ) ) $=
    wph c1 cS cZ cmul co cmin co c2 cexp co cR cS cZ cmin co c2 cexp co cmul
      co cmin co c1 cR caddc co c1 cT cZ cmul co cmin co cmul co c1 cR cmin co
      cmul co c1 cR caddc co c1 cR cmin co cmul co c1 cT cZ cmul co cmin co
      cmul co wph c1 cS cZ cmul co cmin co c2 cexp co cR cS cZ cmin co c2 cexp
      co cmul co cmin co c1 cS cZ cmul co cmin co cR cS cZ cmul co cmin co
      caddc co c1 cS cZ cmul co cmin co cR cS cZ cmul co cmin co cmin co cmul
      co c1 cR caddc co c1 cT cZ cmul co cmin co cmul co c1 cR cmin co cmul co
      wph c1 cS cZ cmul co cmin co c2 cexp co cR cS cZ cmin co c2 cexp co cmul
      co cmin co c1 cS cZ cmul co cmin co c2 cexp co cR cS cZ cmul co cmin co
      c2 cexp co cmin co c1 cS cZ cmul co cmin co cR cS cZ cmul co cmin co
      caddc co c1 cS cZ cmul co cmin co cR cS cZ cmul co cmin co cmin co cmul
      co wph cR cS cZ cmin co c2 cexp co cmul co cR cS cZ cmul co cmin co c2
      cexp co c1 cS cZ cmul co cmin co c2 cexp co cmin wph cR cS cZ cmin co c2
      cexp co cmul co cS cS cZ cmin co cmul co c2 cexp co cR cS cZ cmul co
      cmin co c2 cexp co wph cR cS cZ cmin co c2 cexp co cmul co cS c2 cexp co
      cS cZ cmin co c2 cexp co cmul co cS cS cZ cmin co cmul co c2 cexp co wph
      cS c2 cexp co cS cZ cmin co c2 cexp co cmul co cR cS cZ cmin co c2 cexp
      co cmul co wph cS c2 cexp co cR cS cZ cmin co c2 cexp co cmul rmblpol.5
      oveq1d eqcomd wph cS cS cZ cmin co cmul co c2 cexp co cS c2 cexp co cS
      cZ cmin co c2 cexp co cmul co wph cS cS cZ cmin co rmblpol.2 wph cS cZ
      rmblpol.2 rmblpol.4 subcld sqmuld eqcomd eqtrd wph cS cS cZ cmin co cmul
      co cR cS cZ cmul co cmin co c2 cexp wph cS cS cZ cmin co cmul co cS cS
      cmul co cS cZ cmul co cmin co cR cS cZ cmul co cmin co wph cS cS cZ
      rmblpol.2 rmblpol.2 rmblpol.4 subdid wph cS cS cmul co cR cS cZ cmul co
      cmin wph cS cS cmul co cS c2 cexp co cR wph cS c2 cexp co cS cS cmul co
      wph cS rmblpol.2 sqvald eqcomd rmblpol.5 eqtrd oveq1d eqtrd oveq1d eqtrd
      oveq2d wph c1 cS cZ cmul co cmin co cc wcel cR cS cZ cmul co cmin co cc
      wcel c1 cS cZ cmul co cmin co c2 cexp co cR cS cZ cmul co cmin co c2
      cexp co cmin co c1 cS cZ cmul co cmin co cR cS cZ cmul co cmin co caddc
      co c1 cS cZ cmul co cmin co cR cS cZ cmul co cmin co cmin co cmul co
      wceq wph c1 cS cZ cmul co wph 1cnd wph cS cZ rmblpol.2 rmblpol.4 mulcld
      subcld wph cR cS cZ cmul co rmblpol.1 wph cS cZ rmblpol.2 rmblpol.4
      mulcld subcld c1 cS cZ cmul co cmin co cR cS cZ cmul co cmin co subsq
      syl2anc eqtrd wph c1 cS cZ cmul co cmin co cR cS cZ cmul co cmin co
      caddc co c1 cR caddc co c1 cT cZ cmul co cmin co cmul co c1 cS cZ cmul
      co cmin co cR cS cZ cmul co cmin co cmin co c1 cR cmin co cmul wph c1 cS
      cZ cmul co cmin co cR cS cZ cmul co cmin co caddc co c1 cR caddc co cS
      cZ cmul co cS cZ cmul co caddc co cmin co c1 cR caddc co c1 cT cZ cmul
      co cmin co cmul co wph c1 cR caddc co cS cZ cmul co cS cZ cmul co caddc
      co cmin co c1 cS cZ cmul co cmin co cR cS cZ cmul co cmin co caddc co
      wph c1 cR cS cZ cmul co cS cZ cmul co wph 1cnd rmblpol.1 wph cS cZ
      rmblpol.2 rmblpol.4 mulcld wph cS cZ rmblpol.2 rmblpol.4 mulcld addsub4d
      eqcomd wph c1 cR caddc co c1 cT cZ cmul co cmin co cmul co c1 cR caddc
      co cS cZ cmul co cS cZ cmul co caddc co cmin co wph c1 cR caddc co cT cZ
      cmul co cS cZ cmul co cS cZ cmul co caddc co wph c1 cR wph 1cnd
      rmblpol.1 addcld wph cT cZ rmblpol.3 rmblpol.4 mulcld wph c1 cR caddc co
      cT cZ cmul co cmul co c2 cS cZ cmul co cmul co cS cZ cmul co cS cZ cmul
      co caddc co wph c1 cR caddc co cT cZ cmul co cmul co c2 cS cmul co cZ
      cmul co c2 cS cZ cmul co cmul co wph c1 cR caddc co cT cZ cmul co cmul
      co c1 cR caddc co cT cmul co cZ cmul co c2 cS cmul co cZ cmul co wph c1
      cR caddc co cT cmul co cZ cmul co c1 cR caddc co cT cZ cmul co cmul co
      wph c1 cR caddc co cT cZ wph c1 cR wph 1cnd rmblpol.1 addcld rmblpol.3
      rmblpol.4 mulassd eqcomd wph c1 cR caddc co cT cmul co c2 cS cmul co cZ
      cmul rmblpol.6 oveq1d eqtrd wph c2 cS cZ wph 2cnd rmblpol.2 rmblpol.4
      mulassd eqtrd wph cS cZ cmul co wph cS cZ rmblpol.2 rmblpol.4 mulcld
      2timesd eqtrd mul1subeqd eqcomd eqtrd wph c1 cR cS cZ cmul co wph 1cnd
      rmblpol.1 wph cS cZ rmblpol.2 rmblpol.4 mulcld nnncan2d oveq12d eqtrd
      wph c1 cR caddc co c1 cT cZ cmul co cmin co c1 cR cmin co wph c1 cR wph
      1cnd rmblpol.1 addcld wph c1 cT cZ cmul co wph 1cnd wph cT cZ rmblpol.3
      rmblpol.4 mulcld subcld wph c1 cR wph 1cnd rmblpol.1 subcld mul32d eqtrd
      $.
  rmblrat.1 $e |- ( ph -> Y e. CC ) $.
  rmblrat.2 $e |- ( ph -> ( Y x. ( 1 - ( S x. Z ) ) ) = ( S - Z ) ) $.
  rmblrat.3 $e |- ( ph -> ( 1 - ( S x. Z ) ) =/= 0 ) $.
  rmblrat.4 $e |- ( ph -> ( ( 1 + R ) x. ( 1 - R ) ) =/= 0 ) $.
  rmblrat.5 $e |- ( ph -> ( 1 - ( T x. Z ) ) =/= 0 ) $.
  rmblrat.6 $e |- ( ph -> ( 1 - ( R x. ( Y ^ 2 ) ) ) =/= 0 ) $.
  $( After cancellation the normalized degree-two map is a conjugated square.
    $)
  rmblrat $p |- ( ph -> ( Z x. ( ( T - Z ) / ( 1 - ( T x. Z ) ) ) ) = ( ( R -
    ( Y ^ 2 ) ) / ( 1 - ( R x. ( Y ^ 2 ) ) ) ) ) $=
    wph cR cY c2 cexp co cmin co c1 cR cY c2 cexp co cmul co cmin co cdiv co
      cZ cT cZ cmin co c1 cT cZ cmul co cmin co cdiv co cmul co wph cR cY c2
      cexp co cmin co c1 cR cY c2 cexp co cmul co cmin co cdiv co cZ cT cZ
      cmin co cmul co c1 cT cZ cmul co cmin co cdiv co cZ cT cZ cmin co c1 cT
      cZ cmul co cmin co cdiv co cmul co wph cR cY c2 cexp co cmin co c1 cR cY
      c2 cexp co cmul co cmin co cdiv co c1 cR caddc co c1 cR cmin co cmul co
      cZ cT cZ cmin co cmul co cmul co c1 cR caddc co c1 cR cmin co cmul co c1
      cT cZ cmul co cmin co cmul co cdiv co cZ cT cZ cmin co cmul co c1 cT cZ
      cmul co cmin co cdiv co wph cR cY c2 cexp co cmin co c1 cR cY c2 cexp co
      cmul co cmin co cdiv co cR cY c2 cexp co cmin co c1 cS cZ cmul co cmin
      co c2 cexp co cmul co c1 cR cY c2 cexp co cmul co cmin co c1 cS cZ cmul
      co cmin co c2 cexp co cmul co cdiv co c1 cR caddc co c1 cR cmin co cmul
      co cZ cT cZ cmin co cmul co cmul co c1 cR caddc co c1 cR cmin co cmul co
      c1 cT cZ cmul co cmin co cmul co cdiv co wph cR cY c2 cexp co cmin co c1
      cS cZ cmul co cmin co c2 cexp co cmul co c1 cR cY c2 cexp co cmul co
      cmin co c1 cS cZ cmul co cmin co c2 cexp co cmul co cdiv co cR cY c2
      cexp co cmin co c1 cR cY c2 cexp co cmul co cmin co cdiv co wph cR cY c2
      cexp co cmin co c1 cR cY c2 cexp co cmul co cmin co c1 cS cZ cmul co
      cmin co c2 cexp co wph cR cY c2 cexp co rmblpol.1 wph cY rmblrat.1 sqcld
      subcld wph c1 cR cY c2 cexp co cmul co wph 1cnd wph cR cY c2 cexp co
      rmblpol.1 wph cY rmblrat.1 sqcld mulcld subcld wph c1 cS cZ cmul co cmin
      co wph c1 cS cZ cmul co wph 1cnd wph cS cZ rmblpol.2 rmblpol.4 mulcld
      subcld sqcld rmblrat.6 wph c1 cS cZ cmul co cmin co c2 cexp co cc0 wne
      c1 cS cZ cmul co cmin co cc0 wne rmblrat.3 wph c1 cS cZ cmul co cmin co
      cc wcel c1 cS cZ cmul co cmin co c2 cexp co cc0 wne c1 cS cZ cmul co
      cmin co cc0 wne wb wph c1 cS cZ cmul co wph 1cnd wph cS cZ rmblpol.2
      rmblpol.4 mulcld subcld c1 cS cZ cmul co cmin co sqne0 syl mpbird
      divcan5rd eqcomd wph cR cY c2 cexp co cmin co c1 cS cZ cmul co cmin co
      c2 cexp co cmul co c1 cR caddc co c1 cR cmin co cmul co cZ cT cZ cmin co
      cmul co cmul co c1 cR cY c2 cexp co cmul co cmin co c1 cS cZ cmul co
      cmin co c2 cexp co cmul co c1 cR caddc co c1 cR cmin co cmul co c1 cT cZ
      cmul co cmin co cmul co cdiv wph cR cY c2 cexp co cmin co c1 cS cZ cmul
      co cmin co c2 cexp co cmul co cR c1 cS cZ cmul co cmin co c2 cexp co
      cmul co cS cZ cmin co c2 cexp co cmin co c1 cR caddc co c1 cR cmin co
      cmul co cZ cT cZ cmin co cmul co cmul co wph cR cY c2 cexp co cmin co c1
      cS cZ cmul co cmin co c2 cexp co cmul co cR c1 cS cZ cmul co cmin co c2
      cexp co cmul co cY c2 cexp co c1 cS cZ cmul co cmin co c2 cexp co cmul
      co cmin co cR c1 cS cZ cmul co cmin co c2 cexp co cmul co cS cZ cmin co
      c2 cexp co cmin co wph cR cY c2 cexp co c1 cS cZ cmul co cmin co c2 cexp
      co rmblpol.1 wph cY rmblrat.1 sqcld wph c1 cS cZ cmul co cmin co wph c1
      cS cZ cmul co wph 1cnd wph cS cZ rmblpol.2 rmblpol.4 mulcld subcld sqcld
      subdird wph cY c2 cexp co c1 cS cZ cmul co cmin co c2 cexp co cmul co cS
      cZ cmin co c2 cexp co cR c1 cS cZ cmul co cmin co c2 cexp co cmul co
      cmin wph cY c2 cexp co c1 cS cZ cmul co cmin co c2 cexp co cmul co cY c1
      cS cZ cmul co cmin co cmul co c2 cexp co cS cZ cmin co c2 cexp co wph cY
      c1 cS cZ cmul co cmin co cmul co c2 cexp co cY c2 cexp co c1 cS cZ cmul
      co cmin co c2 cexp co cmul co wph cY c1 cS cZ cmul co cmin co rmblrat.1
      wph c1 cS cZ cmul co wph 1cnd wph cS cZ rmblpol.2 rmblpol.4 mulcld
      subcld sqmuld eqcomd wph cY c1 cS cZ cmul co cmin co cmul co cS cZ cmin
      co c2 cexp rmblrat.2 oveq1d eqtrd oveq2d eqtrd wph cR cS cT cZ rmblpol.1
      rmblpol.2 rmblpol.3 rmblpol.4 rmblpol.5 rmblpol.6 rmblnum eqtrd wph c1
      cR cY c2 cexp co cmul co cmin co c1 cS cZ cmul co cmin co c2 cexp co
      cmul co c1 cS cZ cmul co cmin co c2 cexp co cR cS cZ cmin co c2 cexp co
      cmul co cmin co c1 cR caddc co c1 cR cmin co cmul co c1 cT cZ cmul co
      cmin co cmul co wph c1 cR cY c2 cexp co cmul co cmin co c1 cS cZ cmul co
      cmin co c2 cexp co cmul co c1 c1 cS cZ cmul co cmin co c2 cexp co cmul
      co cR cY c2 cexp co cmul co c1 cS cZ cmul co cmin co c2 cexp co cmul co
      cmin co c1 cS cZ cmul co cmin co c2 cexp co cR cS cZ cmin co c2 cexp co
      cmul co cmin co wph c1 cR cY c2 cexp co cmul co c1 cS cZ cmul co cmin co
      c2 cexp co wph 1cnd wph cR cY c2 cexp co rmblpol.1 wph cY rmblrat.1
      sqcld mulcld wph c1 cS cZ cmul co cmin co wph c1 cS cZ cmul co wph 1cnd
      wph cS cZ rmblpol.2 rmblpol.4 mulcld subcld sqcld subdird wph c1 c1 cS
      cZ cmul co cmin co c2 cexp co cmul co c1 cS cZ cmul co cmin co c2 cexp
      co cR cY c2 cexp co cmul co c1 cS cZ cmul co cmin co c2 cexp co cmul co
      cR cS cZ cmin co c2 cexp co cmul co cmin wph c1 cS cZ cmul co cmin co c2
      cexp co wph c1 cS cZ cmul co cmin co wph c1 cS cZ cmul co wph 1cnd wph
      cS cZ rmblpol.2 rmblpol.4 mulcld subcld sqcld mullidd wph cR cY c2 cexp
      co cmul co c1 cS cZ cmul co cmin co c2 cexp co cmul co cR cY c2 cexp co
      c1 cS cZ cmul co cmin co c2 cexp co cmul co cmul co cR cS cZ cmin co c2
      cexp co cmul co wph cR cY c2 cexp co c1 cS cZ cmul co cmin co c2 cexp co
      rmblpol.1 wph cY rmblrat.1 sqcld wph c1 cS cZ cmul co cmin co wph c1 cS
      cZ cmul co wph 1cnd wph cS cZ rmblpol.2 rmblpol.4 mulcld subcld sqcld
      mulassd wph cY c2 cexp co c1 cS cZ cmul co cmin co c2 cexp co cmul co cS
      cZ cmin co c2 cexp co cR cmul wph cY c2 cexp co c1 cS cZ cmul co cmin co
      c2 cexp co cmul co cY c1 cS cZ cmul co cmin co cmul co c2 cexp co cS cZ
      cmin co c2 cexp co wph cY c1 cS cZ cmul co cmin co cmul co c2 cexp co cY
      c2 cexp co c1 cS cZ cmul co cmin co c2 cexp co cmul co wph cY c1 cS cZ
      cmul co cmin co rmblrat.1 wph c1 cS cZ cmul co wph 1cnd wph cS cZ
      rmblpol.2 rmblpol.4 mulcld subcld sqmuld eqcomd wph cY c1 cS cZ cmul co
      cmin co cmul co cS cZ cmin co c2 cexp rmblrat.2 oveq1d eqtrd oveq2d
      eqtrd oveq12d eqtrd wph cR cS cT cZ rmblpol.1 rmblpol.2 rmblpol.3
      rmblpol.4 rmblpol.5 rmblpol.6 rmbldenom eqtrd oveq12d eqtrd wph cZ cT cZ
      cmin co cmul co c1 cT cZ cmul co cmin co c1 cR caddc co c1 cR cmin co
      cmul co wph cZ cT cZ cmin co rmblpol.4 wph cT cZ rmblpol.3 rmblpol.4
      subcld mulcld wph c1 cT cZ cmul co wph 1cnd wph cT cZ rmblpol.3
      rmblpol.4 mulcld subcld wph c1 cR caddc co c1 cR cmin co wph c1 cR wph
      1cnd rmblpol.1 addcld wph c1 cR wph 1cnd rmblpol.1 subcld mulcld
      rmblrat.5 rmblrat.4 divcan5d eqtrd wph cZ cT cZ cmin co c1 cT cZ cmul co
      cmin co rmblpol.4 wph cT cZ rmblpol.3 rmblpol.4 subcld wph c1 cT cZ cmul
      co wph 1cnd wph cT cZ rmblpol.3 rmblpol.4 mulcld subcld rmblrat.5
      divassd eqtrd eqcomd $.
$}

${
  rmblsq.1 $e |- ( ph -> Y e. CC ) $.
  rmblsq.2 $e |- ( ph -> ( abs ` Y ) < 1 ) $.
  $( Squaring preserves the open unit disk. $)
  rmblsq $p |- ( ph -> ( abs ` ( Y ^ 2 ) ) < 1 ) $=
    wph cY c2 cexp co cabs cfv cY cabs cfv c2 cexp co c1 clt wph cY c2
      rmblsq.1 c2 cn0 wcel wph 2nn0 a1i absexpd wph cY cabs cfv c2 wph cY
      rmblsq.1 abscld c2 cn wcel wph 2nn a1i wph cY rmblsq.1 absge0d rmblsq.2
      explt1d eqbrtrd $.
$}

${
  rmblnorm.1 $e |- ( ph -> R e. RR ) $.
  rmblnorm.2 $e |- ( ph -> 0 < R ) $.
  rmblnorm.3 $e |- ( ph -> R < 1 ) $.
  rmblnorm.4 $e |- ( ph -> Z e. CC ) $.
  rmblnorm.5 $e |- ( ph -> ( abs ` Z ) < 1 ) $.
  $( The real-direction correction is the square between the two real disk
    involutions. All denominators are nonzero on the open disk. $)
  rmblnorm $p |- ( ph -> ( Z x. ( ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) - Z
    ) / ( 1 - ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) x. Z ) ) ) ) = ( ( R - (
    ( ( ( sqrt ` R ) - Z ) / ( 1 - ( ( sqrt ` R ) x. Z ) ) ) ^ 2 ) ) / ( 1 - (
    R x. ( ( ( ( sqrt ` R ) - Z ) / ( 1 - ( ( sqrt ` R ) x. Z ) ) ) ^ 2 ) ) )
    ) ) $=
    wph cR cR csqrt cfv c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cR
      csqrt cfv cZ cmin co c1 cR csqrt cfv cZ cmul co cmin co cdiv co cZ wph
      cR rmblnorm.1 recnd wph cR csqrt cfv wph cR rmblnorm.1 rmblnorm.2
      rmblnorm.3 rmrtsqre recnd wph c2 cR csqrt cfv cmul co c1 cR caddc co
      cdiv co wph cR rmblnorm.1 rmblnorm.2 rmblnorm.3 rmrtre recnd rmblnorm.4
      wph cR wph cR rmblnorm.1 recnd sqsqrtd wph c2 cR csqrt cfv cmul co c1 cR
      caddc co wph c2 cR csqrt cfv wph 2cnd wph cR csqrt cfv wph cR rmblnorm.1
      rmblnorm.2 rmblnorm.3 rmrtsqre recnd mulcld wph c1 cR wph 1cnd wph cR
      rmblnorm.1 recnd addcld wph c1 cR caddc co wph cR rmblnorm.1 rmblnorm.2
      rmblnorm.3 rmrtden rpne0d divcan2d wph cR csqrt cfv cZ wph cR rmblnorm.1
      rmblnorm.2 rmblnorm.3 rmrtsqre wph cc0 cR csqrt cfv wph 0red wph cR
      rmblnorm.1 rmblnorm.2 rmblnorm.3 rmrtsqre wph cR rmblnorm.1 rmblnorm.2
      rmblnorm.3 rmrtsqpos ltled wph cR rmblnorm.1 rmblnorm.2 rmblnorm.3
      rmrtsqlt rmblnorm.4 rmblnorm.5 rmmbcl wph cR csqrt cfv cZ cmin co c1 cR
      csqrt cfv cZ cmul co cmin co wph cR csqrt cfv cZ wph cR csqrt cfv wph cR
      rmblnorm.1 rmblnorm.2 rmblnorm.3 rmrtsqre recnd rmblnorm.4 subcld wph c1
      cR csqrt cfv cZ cmul co wph 1cnd wph cR csqrt cfv cZ wph cR csqrt cfv
      wph cR rmblnorm.1 rmblnorm.2 rmblnorm.3 rmrtsqre recnd rmblnorm.4 mulcld
      subcld wph cR csqrt cfv cZ wph cR rmblnorm.1 rmblnorm.2 rmblnorm.3
      rmrtsqre wph cc0 cR csqrt cfv wph 0red wph cR rmblnorm.1 rmblnorm.2
      rmblnorm.3 rmrtsqre wph cR rmblnorm.1 rmblnorm.2 rmblnorm.3 rmrtsqpos
      ltled wph cR rmblnorm.1 rmblnorm.2 rmblnorm.3 rmrtsqlt rmblnorm.4
      rmblnorm.5 rmmbden divcan1d wph cR csqrt cfv cZ wph cR rmblnorm.1
      rmblnorm.2 rmblnorm.3 rmrtsqre wph cc0 cR csqrt cfv wph 0red wph cR
      rmblnorm.1 rmblnorm.2 rmblnorm.3 rmrtsqre wph cR rmblnorm.1 rmblnorm.2
      rmblnorm.3 rmrtsqpos ltled wph cR rmblnorm.1 rmblnorm.2 rmblnorm.3
      rmrtsqlt rmblnorm.4 rmblnorm.5 rmmbden wph c1 cR caddc co c1 cR cmin co
      cmul co wph c1 cR caddc co c1 cR cmin co wph cR rmblnorm.1 rmblnorm.2
      rmblnorm.3 rmrtden wph cR rmblnorm.1 rmblnorm.2 rmblnorm.3 rmrtsub
      rpmulcld rpne0d wph c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cZ
      wph cR rmblnorm.1 rmblnorm.2 rmblnorm.3 rmrtre wph cc0 c2 cR csqrt cfv
      cmul co c1 cR caddc co cdiv co wph 0red wph cR rmblnorm.1 rmblnorm.2
      rmblnorm.3 rmrtre wph cR rmblnorm.1 rmblnorm.2 rmblnorm.3 rmrtpos ltled
      wph cR rmblnorm.1 rmblnorm.2 rmblnorm.3 rmrate rmblnorm.4 rmblnorm.5
      rmmbden wph cR cR csqrt cfv cZ cmin co c1 cR csqrt cfv cZ cmul co cmin
      co cdiv co c2 cexp co rmblnorm.1 wph cc0 cR wph 0red rmblnorm.1
      rmblnorm.2 ltled rmblnorm.3 wph cR csqrt cfv cZ cmin co c1 cR csqrt cfv
      cZ cmul co cmin co cdiv co wph cR csqrt cfv cZ wph cR rmblnorm.1
      rmblnorm.2 rmblnorm.3 rmrtsqre wph cc0 cR csqrt cfv wph 0red wph cR
      rmblnorm.1 rmblnorm.2 rmblnorm.3 rmrtsqre wph cR rmblnorm.1 rmblnorm.2
      rmblnorm.3 rmrtsqpos ltled wph cR rmblnorm.1 rmblnorm.2 rmblnorm.3
      rmrtsqlt rmblnorm.4 rmblnorm.5 rmmbcl sqcld wph cR csqrt cfv cZ cmin co
      c1 cR csqrt cfv cZ cmul co cmin co cdiv co wph cR csqrt cfv cZ wph cR
      rmblnorm.1 rmblnorm.2 rmblnorm.3 rmrtsqre wph cc0 cR csqrt cfv wph 0red
      wph cR rmblnorm.1 rmblnorm.2 rmblnorm.3 rmrtsqre wph cR rmblnorm.1
      rmblnorm.2 rmblnorm.3 rmrtsqpos ltled wph cR rmblnorm.1 rmblnorm.2
      rmblnorm.3 rmrtsqlt rmblnorm.4 rmblnorm.5 rmmbcl wph cR csqrt cfv cZ wph
      cR rmblnorm.1 rmblnorm.2 rmblnorm.3 rmrtsqre wph cc0 cR csqrt cfv wph
      0red wph cR rmblnorm.1 rmblnorm.2 rmblnorm.3 rmrtsqre wph cR rmblnorm.1
      rmblnorm.2 rmblnorm.3 rmrtsqpos ltled wph cR rmblnorm.1 rmblnorm.2
      rmblnorm.3 rmrtsqlt rmblnorm.4 rmblnorm.5 rmmob rmblsq rmmbden rmblrat
      $.
$}

${
  rmblfac.1 $e |- ( ph -> R e. RR ) $.
  rmblfac.2 $e |- ( ph -> 0 < R ) $.
  rmblfac.3 $e |- ( ph -> R < 1 ) $.
  rmblfac.4 $e |- ( ph -> C e. CC ) $.
  rmblfac.5 $e |- ( ph -> ( abs ` C ) = 1 ) $.
  rmblfac.6 $e |- ( ph -> Z e. CC ) $.
  rmblfac.7 $e |- ( ph -> ( abs ` Z ) < 1 ) $.
  $( After rotation by C the Blaschke correction factors as a disk involution,
    squaring, and a second disk involution. $)
  rmblfac $p |- ( ph -> ( C x. ( Z x. ( ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R )
    ) - ( C x. Z ) ) / ( 1 - ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) x. ( C x.
    Z ) ) ) ) ) ) = ( ( R - ( ( ( ( sqrt ` R ) - ( C x. Z ) ) / ( 1 - ( ( sqrt
    ` R ) x. ( C x. Z ) ) ) ) ^ 2 ) ) / ( 1 - ( R x. ( ( ( ( sqrt ` R ) - ( C
    x. Z ) ) / ( 1 - ( ( sqrt ` R ) x. ( C x. Z ) ) ) ) ^ 2 ) ) ) ) ) $=
    wph cC cZ c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cZ cmul co
      cmin co c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cZ cmul co
      cmul co cmin co cdiv co cmul co cmul co cC cZ cmul co c2 cR csqrt cfv
      cmul co c1 cR caddc co cdiv co cC cZ cmul co cmin co c1 c2 cR csqrt cfv
      cmul co c1 cR caddc co cdiv co cC cZ cmul co cmul co cmin co cdiv co
      cmul co cR cR csqrt cfv cC cZ cmul co cmin co c1 cR csqrt cfv cC cZ cmul
      co cmul co cmin co cdiv co c2 cexp co cmin co c1 cR cR csqrt cfv cC cZ
      cmul co cmin co c1 cR csqrt cfv cC cZ cmul co cmul co cmin co cdiv co c2
      cexp co cmul co cmin co cdiv co wph cC cZ cmul co c2 cR csqrt cfv cmul
      co c1 cR caddc co cdiv co cC cZ cmul co cmin co c1 c2 cR csqrt cfv cmul
      co c1 cR caddc co cdiv co cC cZ cmul co cmul co cmin co cdiv co cmul co
      cC cZ c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cZ cmul co cmin
      co c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cZ cmul co cmul
      co cmin co cdiv co cmul co cmul co wph cC cZ c2 cR csqrt cfv cmul co c1
      cR caddc co cdiv co cC cZ cmul co cmin co c1 c2 cR csqrt cfv cmul co c1
      cR caddc co cdiv co cC cZ cmul co cmul co cmin co cdiv co rmblfac.4
      rmblfac.6 wph cC c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cZ wph
      cR rmblfac.1 rmblfac.2 rmblfac.3 rmrtre wph cc0 c2 cR csqrt cfv cmul co
      c1 cR caddc co cdiv co wph 0red wph cR rmblfac.1 rmblfac.2 rmblfac.3
      rmrtre wph cR rmblfac.1 rmblfac.2 rmblfac.3 rmrtpos ltled wph cR
      rmblfac.1 rmblfac.2 rmblfac.3 rmrate rmblfac.4 rmblfac.5 rmblfac.6
      rmblfac.7 rmblmcl mulassd eqcomd wph cR cC cZ cmul co rmblfac.1
      rmblfac.2 rmblfac.3 wph cC cZ rmblfac.4 rmblfac.6 mulcld wph cC cZ
      rmblfac.4 rmblfac.5 rmblfac.6 rmblfac.7 rmblrtlt rmblnorm eqtrd $.
$}

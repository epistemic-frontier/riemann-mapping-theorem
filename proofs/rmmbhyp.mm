  $( Strict two-point contraction. Throughout this section d(X,Y) denotes the
    absolute value of (X - Y) / (1 - conjugate(X) Y). The proofs use only
    field arithmetic and the open disk hypotheses. $)
${
  rmmbhd.1 $e |- ( ph -> X e. CC ) $.
  rmmbhd.2 $e |- ( ph -> ( abs ` X ) < 1 ) $.
  rmmbhd.3 $e |- ( ph -> Y e. CC ) $.
  rmmbhd.4 $e |- ( ph -> ( abs ` Y ) < 1 ) $.
  $( The denominator in the pseudohyperbolic distance does not vanish. $)
  rmmbhd $p |- ( ph -> ( 1 - ( ( * ` X ) x. Y ) ) =/= 0 ) $=
    wph cX ccj cfv cX cY rmmbhd.1 wph cX rmmbhd.1 cjcld wph cX ccj cfv eqidd
      rmmbhd.3 rmmbhd.2 rmmbhd.4 rmmbcden $.
  $( Complex closure of the quotient defining the pseudohyperbolic distance.
    $)
  rmmbhcl $p |- ( ph -> ( ( X - Y ) / ( 1 - ( ( * ` X ) x. Y ) ) ) e. CC ) $=
    wph cX ccj cfv cX cY rmmbhd.1 wph cX rmmbhd.1 cjcld wph cX ccj cfv eqidd
      rmmbhd.3 rmmbhd.2 rmmbhd.4 rmmbccl $.
  $( The pseudohyperbolic distance is less than one. $)
  rmmbhlt $p |- ( ph -> ( abs ` ( ( X - Y ) / ( 1 - ( ( * ` X ) x. Y ) ) ) ) <
    1 ) $=
    wph cX ccj cfv cX cY rmmbhd.1 wph cX rmmbhd.1 cjcld wph cX ccj cfv eqidd
      rmmbhd.3 rmmbhd.2 rmmbhd.4 rmmbclt $.
  $( The pseudohyperbolic distance as a ratio of absolute values. $)
  rmmbhab $p |- ( ph -> ( abs ` ( ( X - Y ) / ( 1 - ( ( * ` X ) x. Y ) ) ) ) =
    ( ( abs ` ( X - Y ) ) / ( abs ` ( 1 - ( ( * ` X ) x. Y ) ) ) ) ) $=
    wph cX cY cmin co c1 cX ccj cfv cY cmul co cmin co wph cX cY rmmbhd.1
      rmmbhd.3 subcld wph c1 cX ccj cfv cY cmul co wph 1cnd wph cX ccj cfv cY
      wph cX rmmbhd.1 cjcld rmmbhd.3 mulcld subcld wph cX cY rmmbhd.1 rmmbhd.2
      rmmbhd.3 rmmbhd.4 rmmbhd absdivd $.
  rmmbhrp.1 $e |- ( ph -> X =/= Y ) $.
  $( Distinct points have strictly positive pseudohyperbolic distance. $)
  rmmbhrp $p |- ( ph -> ( abs ` ( ( X - Y ) / ( 1 - ( ( * ` X ) x. Y ) ) ) )
    e. RR+ ) $=
    wph cX cY cmin co c1 cX ccj cfv cY cmul co cmin co cdiv co wph cX cY
      rmmbhd.1 rmmbhd.2 rmmbhd.3 rmmbhd.4 rmmbhcl wph cX cY cmin co c1 cX ccj
      cfv cY cmul co cmin co wph cX cY rmmbhd.1 rmmbhd.3 subcld wph c1 cX ccj
      cfv cY cmul co wph 1cnd wph cX ccj cfv cY wph cX rmmbhd.1 cjcld rmmbhd.3
      mulcld subcld wph cX cY rmmbhd.1 rmmbhd.3 rmmbhrp.1 subne0d wph cX cY
      rmmbhd.1 rmmbhd.2 rmmbhd.3 rmmbhd.4 rmmbhd divne0d absrpcld $.
$}

${
  rmmbhrot.1 $e |- ( ph -> C e. CC ) $.
  rmmbhrot.2 $e |- ( ph -> ( abs ` C ) = 1 ) $.
  rmmbhrot.3 $e |- ( ph -> X e. CC ) $.
  rmmbhrot.4 $e |- ( ph -> ( abs ` X ) < 1 ) $.
  rmmbhrot.5 $e |- ( ph -> Y e. CC ) $.
  rmmbhrot.6 $e |- ( ph -> ( abs ` Y ) < 1 ) $.
  $( Rotations are isometries for the pseudohyperbolic distance. $)
  rmmbhrot $p |- ( ph -> ( abs ` ( ( ( C x. X ) - ( C x. Y ) ) / ( 1 - ( ( * `
    ( C x. X ) ) x. ( C x. Y ) ) ) ) ) = ( abs ` ( ( X - Y ) / ( 1 - ( ( * ` X
    ) x. Y ) ) ) ) ) $=
    wph cC cX cmul co cC cY cmul co cmin co c1 cC cX cmul co ccj cfv cC cY
      cmul co cmul co cmin co cdiv co cabs cfv cX cY cmin co cabs cfv c1 cX
      ccj cfv cY cmul co cmin co cabs cfv cdiv co cX cY cmin co c1 cX ccj cfv
      cY cmul co cmin co cdiv co cabs cfv wph cC cX cmul co cC cY cmul co cmin
      co c1 cC cX cmul co ccj cfv cC cY cmul co cmul co cmin co cdiv co cabs
      cfv cC cX cmul co cC cY cmul co cmin co cabs cfv c1 cC cX cmul co ccj
      cfv cC cY cmul co cmul co cmin co cabs cfv cdiv co cX cY cmin co cabs
      cfv c1 cX ccj cfv cY cmul co cmin co cabs cfv cdiv co wph cC cX cmul co
      cC cY cmul co wph cC cX rmmbhrot.1 rmmbhrot.3 mulcld wph cC cX
      rmmbhrot.1 rmmbhrot.2 rmmbhrot.3 rmmbhrot.4 rmblrtlt wph cC cY
      rmmbhrot.1 rmmbhrot.5 mulcld wph cC cY rmmbhrot.1 rmmbhrot.2 rmmbhrot.5
      rmmbhrot.6 rmblrtlt rmmbhab wph cC cX cmul co cC cY cmul co cmin co cabs
      cfv cX cY cmin co cabs cfv c1 cC cX cmul co ccj cfv cC cY cmul co cmul
      co cmin co cabs cfv c1 cX ccj cfv cY cmul co cmin co cabs cfv cdiv wph
      cC cX cmul co cC cY cmul co cmin co cabs cfv cC cX cY cmin co cmul co
      cabs cfv cX cY cmin co cabs cfv wph cC cX cmul co cC cY cmul co cmin co
      cC cX cY cmin co cmul co cabs wph cC cX cY cmin co cmul co cC cX cmul co
      cC cY cmul co cmin co wph cC cX cY rmmbhrot.1 rmmbhrot.3 rmmbhrot.5
      subdid eqcomd fveq2d wph cC cX cY cmin co rmmbhrot.1 rmmbhrot.2 wph cX
      cY rmmbhrot.3 rmmbhrot.5 subcld rmblrot eqtrd wph c1 cC cX cmul co ccj
      cfv cC cY cmul co cmul co cmin co c1 cX ccj cfv cY cmul co cmin co cabs
      wph cC cX cmul co ccj cfv cC cY cmul co cmul co cX ccj cfv cY cmul co c1
      cmin wph cC cX cmul co ccj cfv cC cY cmul co cmul co c1 cX ccj cfv cY
      cmul co cmul co cX ccj cfv cY cmul co wph cC cX cmul co ccj cfv cC cY
      cmul co cmul co cC ccj cfv cC cmul co cX ccj cfv cY cmul co cmul co c1
      cX ccj cfv cY cmul co cmul co wph cC cX cmul co ccj cfv cC cY cmul co
      cmul co cC ccj cfv cX ccj cfv cmul co cC cY cmul co cmul co cC ccj cfv
      cC cmul co cX ccj cfv cY cmul co cmul co wph cC cX cmul co ccj cfv cC
      ccj cfv cX ccj cfv cmul co cC cY cmul co cmul wph cC cX rmmbhrot.1
      rmmbhrot.3 cjmuld oveq1d wph cC ccj cfv cX ccj cfv cC cY wph cC
      rmmbhrot.1 cjcld wph cX rmmbhrot.3 cjcld rmmbhrot.1 rmmbhrot.5 mul4d
      eqtrd wph cC ccj cfv cC cmul co c1 cX ccj cfv cY cmul co cmul wph cC ccj
      cfv cC cmul co cC cC ccj cfv cmul co c1 wph cC ccj cfv cC wph cC
      rmmbhrot.1 cjcld rmmbhrot.1 mulcomd wph cC rmmbhrot.1 rmmbhrot.2
      rmmbprod eqtrd oveq1d eqtrd wph cX ccj cfv cY cmul co wph cX ccj cfv cY
      wph cX rmmbhrot.3 cjcld rmmbhrot.5 mulcld mullidd eqtrd oveq2d fveq2d
      oveq12d eqtrd wph cX cY cmin co c1 cX ccj cfv cY cmul co cmin co cdiv co
      cabs cfv cX cY cmin co cabs cfv c1 cX ccj cfv cY cmul co cmin co cabs
      cfv cdiv co wph cX cY rmmbhrot.3 rmmbhrot.4 rmmbhrot.5 rmmbhrot.6
      rmmbhab eqcomd eqtrd $.
$}

${
  rmmbhcan.1 $e |- ( ph -> A e. CC ) $.
  rmmbhcan.2 $e |- ( ph -> ( abs ` A ) < 1 ) $.
  rmmbhcan.3 $e |- ( ph -> B e. CC ) $.
  rmmbhcan.4 $e |- ( ph -> ( abs ` B ) < 1 ) $.
  rmmbhcan.5 $e |- ( ph -> X e. CC ) $.
  rmmbhcan.6 $e |- ( ph -> ( abs ` X ) < 1 ) $.
  rmmbhcan.7 $e |- ( ph -> Y e. CC ) $.
  rmmbhcan.8 $e |- ( ph -> ( abs ` Y ) < 1 ) $.
  rmmbhcan.9 $e |- ( ph -> D e. CC ) $.
  rmmbhcan.10 $e |- ( ph -> D =/= 0 ) $.
  rmmbhcan.11 $e |- ( ph -> E e. CC ) $.
  rmmbhcan.12 $e |- ( ph -> E =/= 0 ) $.
  rmmbhcan.13 $e |- ( ph -> ( ( B - A ) x. D ) = ( ( X - Y ) x. E ) ) $.
  rmmbhcan.14 $e |- ( ph -> ( ( 1 - ( ( * ` A ) x. B ) ) x. D ) = ( ( 1 - ( (
    * ` X ) x. Y ) ) x. ( * ` E ) ) ) $.
  $( Two cross-multiplied identities suffice for an isometry. The conjugation
    of E has no effect on its absolute value. $)
  rmmbhcan $p |- ( ph -> ( abs ` ( ( A - B ) / ( 1 - ( ( * ` A ) x. B ) ) ) )
    = ( abs ` ( ( X - Y ) / ( 1 - ( ( * ` X ) x. Y ) ) ) ) ) $=
    wph cA cB cmin co c1 cA ccj cfv cB cmul co cmin co cdiv co cabs cfv cX cY
      cmin co cabs cfv c1 cX ccj cfv cY cmul co cmin co cabs cfv cdiv co cX cY
      cmin co c1 cX ccj cfv cY cmul co cmin co cdiv co cabs cfv wph cA cB cmin
      co c1 cA ccj cfv cB cmul co cmin co cdiv co cabs cfv cX cY cmin co cabs
      cfv cE cabs cfv cmul co c1 cX ccj cfv cY cmul co cmin co cabs cfv cE
      cabs cfv cmul co cdiv co cX cY cmin co cabs cfv c1 cX ccj cfv cY cmul co
      cmin co cabs cfv cdiv co wph cA cB cmin co c1 cA ccj cfv cB cmul co cmin
      co cdiv co cabs cfv cB cA cmin co cabs cfv cD cabs cfv cmul co c1 cA ccj
      cfv cB cmul co cmin co cabs cfv cD cabs cfv cmul co cdiv co cX cY cmin
      co cabs cfv cE cabs cfv cmul co c1 cX ccj cfv cY cmul co cmin co cabs
      cfv cE cabs cfv cmul co cdiv co wph cA cB cmin co c1 cA ccj cfv cB cmul
      co cmin co cdiv co cabs cfv cB cA cmin co cabs cfv c1 cA ccj cfv cB cmul
      co cmin co cabs cfv cdiv co cB cA cmin co cabs cfv cD cabs cfv cmul co
      c1 cA ccj cfv cB cmul co cmin co cabs cfv cD cabs cfv cmul co cdiv co
      wph cA cB cmin co c1 cA ccj cfv cB cmul co cmin co cdiv co cabs cfv cA
      cB cmin co cabs cfv c1 cA ccj cfv cB cmul co cmin co cabs cfv cdiv co cB
      cA cmin co cabs cfv c1 cA ccj cfv cB cmul co cmin co cabs cfv cdiv co
      wph cA cB rmmbhcan.1 rmmbhcan.2 rmmbhcan.3 rmmbhcan.4 rmmbhab wph cA cB
      cmin co cabs cfv cB cA cmin co cabs cfv c1 cA ccj cfv cB cmul co cmin co
      cabs cfv cdiv wph cA cB rmmbhcan.1 rmmbhcan.3 abssubd oveq1d eqtrd wph
      cB cA cmin co cabs cfv cD cabs cfv cmul co c1 cA ccj cfv cB cmul co cmin
      co cabs cfv cD cabs cfv cmul co cdiv co cB cA cmin co cabs cfv c1 cA ccj
      cfv cB cmul co cmin co cabs cfv cdiv co wph cB cA cmin co cabs cfv c1 cA
      ccj cfv cB cmul co cmin co cabs cfv cD cabs cfv wph cB cA cmin co cabs
      cfv wph cB cA cmin co wph cB cA rmmbhcan.3 rmmbhcan.1 subcld abscld
      recnd wph c1 cA ccj cfv cB cmul co cmin co cabs cfv wph c1 cA ccj cfv cB
      cmul co cmin co wph c1 cA ccj cfv cB cmul co wph 1cnd wph cA ccj cfv cB
      wph cA rmmbhcan.1 cjcld rmmbhcan.3 mulcld subcld abscld recnd wph cD
      cabs cfv wph cD rmmbhcan.9 abscld recnd wph c1 cA ccj cfv cB cmul co
      cmin co wph c1 cA ccj cfv cB cmul co wph 1cnd wph cA ccj cfv cB wph cA
      rmmbhcan.1 cjcld rmmbhcan.3 mulcld subcld wph cA cB rmmbhcan.1
      rmmbhcan.2 rmmbhcan.3 rmmbhcan.4 rmmbhd absne0d wph cD rmmbhcan.9
      rmmbhcan.10 absne0d divcan5rd eqcomd eqtrd wph cB cA cmin co cabs cfv cD
      cabs cfv cmul co cX cY cmin co cabs cfv cE cabs cfv cmul co c1 cA ccj
      cfv cB cmul co cmin co cabs cfv cD cabs cfv cmul co c1 cX ccj cfv cY
      cmul co cmin co cabs cfv cE cabs cfv cmul co cdiv wph cB cA cmin co cabs
      cfv cD cabs cfv cmul co cX cY cmin co cE cmul co cabs cfv cX cY cmin co
      cabs cfv cE cabs cfv cmul co wph cB cA cmin co cabs cfv cD cabs cfv cmul
      co cB cA cmin co cD cmul co cabs cfv cX cY cmin co cE cmul co cabs cfv
      wph cB cA cmin co cD cmul co cabs cfv cB cA cmin co cabs cfv cD cabs cfv
      cmul co wph cB cA cmin co cD wph cB cA rmmbhcan.3 rmmbhcan.1 subcld
      rmmbhcan.9 absmuld eqcomd wph cB cA cmin co cD cmul co cX cY cmin co cE
      cmul co cabs rmmbhcan.13 fveq2d eqtrd wph cX cY cmin co cE wph cX cY
      rmmbhcan.5 rmmbhcan.7 subcld rmmbhcan.11 absmuld eqtrd wph c1 cA ccj cfv
      cB cmul co cmin co cabs cfv cD cabs cfv cmul co c1 cX ccj cfv cY cmul co
      cmin co cabs cfv cE ccj cfv cabs cfv cmul co c1 cX ccj cfv cY cmul co
      cmin co cabs cfv cE cabs cfv cmul co wph c1 cA ccj cfv cB cmul co cmin
      co cabs cfv cD cabs cfv cmul co c1 cX ccj cfv cY cmul co cmin co cE ccj
      cfv cmul co cabs cfv c1 cX ccj cfv cY cmul co cmin co cabs cfv cE ccj
      cfv cabs cfv cmul co wph c1 cA ccj cfv cB cmul co cmin co cabs cfv cD
      cabs cfv cmul co c1 cA ccj cfv cB cmul co cmin co cD cmul co cabs cfv c1
      cX ccj cfv cY cmul co cmin co cE ccj cfv cmul co cabs cfv wph c1 cA ccj
      cfv cB cmul co cmin co cD cmul co cabs cfv c1 cA ccj cfv cB cmul co cmin
      co cabs cfv cD cabs cfv cmul co wph c1 cA ccj cfv cB cmul co cmin co cD
      wph c1 cA ccj cfv cB cmul co wph 1cnd wph cA ccj cfv cB wph cA
      rmmbhcan.1 cjcld rmmbhcan.3 mulcld subcld rmmbhcan.9 absmuld eqcomd wph
      c1 cA ccj cfv cB cmul co cmin co cD cmul co c1 cX ccj cfv cY cmul co
      cmin co cE ccj cfv cmul co cabs rmmbhcan.14 fveq2d eqtrd wph c1 cX ccj
      cfv cY cmul co cmin co cE ccj cfv wph c1 cX ccj cfv cY cmul co wph 1cnd
      wph cX ccj cfv cY wph cX rmmbhcan.5 cjcld rmmbhcan.7 mulcld subcld wph
      cE rmmbhcan.11 cjcld absmuld eqtrd wph cE ccj cfv cabs cfv cE cabs cfv
      c1 cX ccj cfv cY cmul co cmin co cabs cfv cmul wph cE rmmbhcan.11 abscjd
      oveq2d eqtrd oveq12d eqtrd wph cX cY cmin co cabs cfv c1 cX ccj cfv cY
      cmul co cmin co cabs cfv cE cabs cfv wph cX cY cmin co cabs cfv wph cX
      cY cmin co wph cX cY rmmbhcan.5 rmmbhcan.7 subcld abscld recnd wph c1 cX
      ccj cfv cY cmul co cmin co cabs cfv wph c1 cX ccj cfv cY cmul co cmin co
      wph c1 cX ccj cfv cY cmul co wph 1cnd wph cX ccj cfv cY wph cX
      rmmbhcan.5 cjcld rmmbhcan.7 mulcld subcld abscld recnd wph cE cabs cfv
      wph cE rmmbhcan.11 abscld recnd wph c1 cX ccj cfv cY cmul co cmin co wph
      c1 cX ccj cfv cY cmul co wph 1cnd wph cX ccj cfv cY wph cX rmmbhcan.5
      cjcld rmmbhcan.7 mulcld subcld wph cX cY rmmbhcan.5 rmmbhcan.6
      rmmbhcan.7 rmmbhcan.8 rmmbhd absne0d wph cE rmmbhcan.11 rmmbhcan.12
      absne0d divcan5rd eqtrd wph cX cY cmin co c1 cX ccj cfv cY cmul co cmin
      co cdiv co cabs cfv cX cY cmin co cabs cfv c1 cX ccj cfv cY cmul co cmin
      co cabs cfv cdiv co wph cX cY rmmbhcan.5 rmmbhcan.6 rmmbhcan.7
      rmmbhcan.8 rmmbhab eqcomd eqtrd $.
$}

${
  rmmbhnum.1 $e |- ( ph -> T e. CC ) $.
  rmmbhnum.2 $e |- ( ph -> S e. CC ) $.
  rmmbhnum.3 $e |- ( ph -> A e. CC ) $.
  rmmbhnum.4 $e |- ( ph -> B e. CC ) $.
  rmmbhnum.5 $e |- ( ph -> X e. CC ) $.
  rmmbhnum.6 $e |- ( ph -> Y e. CC ) $.
  rmmbhnum.7 $e |- ( ph -> ( T - A ) = ( X x. ( 1 - ( S x. A ) ) ) ) $.
  rmmbhnum.8 $e |- ( ph -> ( T - Y ) = ( B x. ( 1 - ( S x. Y ) ) ) ) $.
  $( Difference formula for a fractional linear map and its inverse, expressed
    without division. $)
  rmmbhnum $p |- ( ph -> ( ( B - A ) x. ( 1 - ( S x. Y ) ) ) = ( ( X - Y ) x.
    ( 1 - ( S x. A ) ) ) ) $=
    wph cB cA cmin co c1 cS cY cmul co cmin co cmul co cX c1 cS cA cmul co
      cmin co cmul co cY c1 cS cA cmul co cmin co cmul co cmin co cX cY cmin
      co c1 cS cA cmul co cmin co cmul co wph cB cA cmin co c1 cS cY cmul co
      cmin co cmul co cT cA cmin co cY cA cS cY cmul co cmul co cmin co cmin
      co cX c1 cS cA cmul co cmin co cmul co cY c1 cS cA cmul co cmin co cmul
      co cmin co wph cB cA cmin co c1 cS cY cmul co cmin co cmul co cT cY cmin
      co cA cA cS cY cmul co cmul co cmin co cmin co cT cA cmin co cY cA cS cY
      cmul co cmul co cmin co cmin co wph cB cA cmin co c1 cS cY cmul co cmin
      co cmul co cB c1 cS cY cmul co cmin co cmul co cA c1 cS cY cmul co cmin
      co cmul co cmin co cT cY cmin co cA cA cS cY cmul co cmul co cmin co
      cmin co wph cB cA c1 cS cY cmul co cmin co rmmbhnum.4 rmmbhnum.3 wph c1
      cS cY cmul co wph 1cnd wph cS cY rmmbhnum.2 rmmbhnum.6 mulcld subcld
      subdird wph cB c1 cS cY cmul co cmin co cmul co cT cY cmin co cA c1 cS
      cY cmul co cmin co cmul co cA cA cS cY cmul co cmul co cmin co cmin wph
      cT cY cmin co cB c1 cS cY cmul co cmin co cmul co rmmbhnum.8 eqcomd wph
      cA cS cY cmul co cA cS cY cmul co cmul co rmmbhnum.3 wph cS cY
      rmmbhnum.2 rmmbhnum.6 mulcld wph cA cS cY cmul co cmul co eqidd
      mul1subeqd oveq12d eqtrd wph cT cY cA cA cS cY cmul co cmul co
      rmmbhnum.1 rmmbhnum.6 rmmbhnum.3 wph cA cS cY cmul co rmmbhnum.3 wph cS
      cY rmmbhnum.2 rmmbhnum.6 mulcld mulcld sub4d eqtrd wph cT cA cmin co cX
      c1 cS cA cmul co cmin co cmul co cY cA cS cY cmul co cmul co cmin co cY
      c1 cS cA cmul co cmin co cmul co cmin rmmbhnum.7 wph cY c1 cS cA cmul co
      cmin co cmul co cY cA cS cY cmul co cmul co cmin co wph cY cS cA cmul co
      cA cS cY cmul co cmul co rmmbhnum.6 wph cS cA rmmbhnum.2 rmmbhnum.3
      mulcld wph cY cS cA rmmbhnum.6 rmmbhnum.2 rmmbhnum.3 mul13d mul1subeqd
      eqcomd oveq12d eqtrd wph cX cY cmin co c1 cS cA cmul co cmin co cmul co
      cX c1 cS cA cmul co cmin co cmul co cY c1 cS cA cmul co cmin co cmul co
      cmin co wph cX cY c1 cS cA cmul co cmin co rmmbhnum.5 rmmbhnum.6 wph c1
      cS cA cmul co wph 1cnd wph cS cA rmmbhnum.2 rmmbhnum.3 mulcld subcld
      subdird eqcomd eqtrd $.
  rmmbhden.1 $e |- ( ph -> ( * ` T ) = S ) $.
  $( The corresponding denominator formula uses the conjugate of the factor
    from the difference formula. $)
  rmmbhden $p |- ( ph -> ( ( 1 - ( ( * ` A ) x. B ) ) x. ( 1 - ( S x. Y ) ) )
    = ( ( 1 - ( ( * ` X ) x. Y ) ) x. ( * ` ( 1 - ( S x. A ) ) ) ) ) $=
    wph c1 cA ccj cfv cB cmul co cmin co c1 cS cY cmul co cmin co cmul co c1
      c1 cS cA cmul co cmin co ccj cfv cmul co cX ccj cfv cY cmul co c1 cS cA
      cmul co cmin co ccj cfv cmul co cmin co c1 cX ccj cfv cY cmul co cmin co
      c1 cS cA cmul co cmin co ccj cfv cmul co wph c1 cA ccj cfv cB cmul co
      cmin co c1 cS cY cmul co cmin co cmul co c1 cS cA cmul co cmin co ccj
      cfv cX ccj cfv cY cmul co c1 cS cA cmul co cmin co ccj cfv cmul co cmin
      co c1 c1 cS cA cmul co cmin co ccj cfv cmul co cX ccj cfv cY cmul co c1
      cS cA cmul co cmin co ccj cfv cmul co cmin co wph c1 cA ccj cfv cB cmul
      co cmin co c1 cS cY cmul co cmin co cmul co c1 cA ccj cfv cT cmul co
      cmin co cS cY cmul co cA ccj cfv cY cmul co cmin co cmin co c1 cS cA
      cmul co cmin co ccj cfv cX ccj cfv cY cmul co c1 cS cA cmul co cmin co
      ccj cfv cmul co cmin co wph c1 cA ccj cfv cB cmul co cmin co c1 cS cY
      cmul co cmin co cmul co c1 cS cY cmul co cmin co cA ccj cfv cT cmul co
      cA ccj cfv cY cmul co cmin co cmin co c1 cA ccj cfv cT cmul co cmin co
      cS cY cmul co cA ccj cfv cY cmul co cmin co cmin co wph c1 cA ccj cfv cB
      cmul co cmin co c1 cS cY cmul co cmin co cmul co c1 c1 cS cY cmul co
      cmin co cmul co cA ccj cfv cB cmul co c1 cS cY cmul co cmin co cmul co
      cmin co c1 cS cY cmul co cmin co cA ccj cfv cT cmul co cA ccj cfv cY
      cmul co cmin co cmin co wph c1 cA ccj cfv cB cmul co c1 cS cY cmul co
      cmin co wph 1cnd wph cA ccj cfv cB wph cA rmmbhnum.3 cjcld rmmbhnum.4
      mulcld wph c1 cS cY cmul co wph 1cnd wph cS cY rmmbhnum.2 rmmbhnum.6
      mulcld subcld subdird wph c1 c1 cS cY cmul co cmin co cmul co c1 cS cY
      cmul co cmin co cA ccj cfv cB cmul co c1 cS cY cmul co cmin co cmul co
      cA ccj cfv cT cmul co cA ccj cfv cY cmul co cmin co cmin wph c1 cS cY
      cmul co cmin co wph c1 cS cY cmul co wph 1cnd wph cS cY rmmbhnum.2
      rmmbhnum.6 mulcld subcld mullidd wph cA ccj cfv cB cmul co c1 cS cY cmul
      co cmin co cmul co cA ccj cfv cT cY cmin co cmul co cA ccj cfv cT cmul
      co cA ccj cfv cY cmul co cmin co wph cA ccj cfv cB cmul co c1 cS cY cmul
      co cmin co cmul co cA ccj cfv cB c1 cS cY cmul co cmin co cmul co cmul
      co cA ccj cfv cT cY cmin co cmul co wph cA ccj cfv cB c1 cS cY cmul co
      cmin co wph cA rmmbhnum.3 cjcld rmmbhnum.4 wph c1 cS cY cmul co wph 1cnd
      wph cS cY rmmbhnum.2 rmmbhnum.6 mulcld subcld mulassd wph cB c1 cS cY
      cmul co cmin co cmul co cT cY cmin co cA ccj cfv cmul wph cT cY cmin co
      cB c1 cS cY cmul co cmin co cmul co rmmbhnum.8 eqcomd oveq2d eqtrd wph
      cA ccj cfv cT cY wph cA rmmbhnum.3 cjcld rmmbhnum.1 rmmbhnum.6 subdid
      eqtrd oveq12d eqtrd wph c1 cS cY cmul co cA ccj cfv cT cmul co cA ccj
      cfv cY cmul co wph 1cnd wph cS cY rmmbhnum.2 rmmbhnum.6 mulcld wph cA
      ccj cfv cT wph cA rmmbhnum.3 cjcld rmmbhnum.1 mulcld wph cA ccj cfv cY
      wph cA rmmbhnum.3 cjcld rmmbhnum.6 mulcld sub4d eqtrd wph c1 cA ccj cfv
      cT cmul co cmin co c1 cS cA cmul co cmin co ccj cfv cS cY cmul co cA ccj
      cfv cY cmul co cmin co cX ccj cfv cY cmul co c1 cS cA cmul co cmin co
      ccj cfv cmul co cmin wph c1 cS cA cmul co cmin co ccj cfv c1 cA ccj cfv
      cT cmul co cmin co wph c1 cS cA cmul co cmin co ccj cfv c1 ccj cfv cS cA
      cmul co ccj cfv cmin co c1 cA ccj cfv cT cmul co cmin co wph c1 cS cA
      cmul co wph 1cnd wph cS cA rmmbhnum.2 rmmbhnum.3 mulcld cjsubd wph c1
      ccj cfv c1 cS cA cmul co ccj cfv cA ccj cfv cT cmul co cmin wph c1 wph
      1red cjred wph cS cA cmul co ccj cfv cT cA ccj cfv cmul co cA ccj cfv cT
      cmul co wph cS cA cmul co ccj cfv cS ccj cfv cA ccj cfv cmul co cT cA
      ccj cfv cmul co wph cS cA rmmbhnum.2 rmmbhnum.3 cjmuld wph cS ccj cfv cT
      cA ccj cfv cmul wph cS ccj cfv cT ccj cfv ccj cfv cT wph cS cT ccj cfv
      ccj wph cT ccj cfv cS rmmbhden.1 eqcomd fveq2d wph cT rmmbhnum.1 cjcjd
      eqtrd oveq1d eqtrd wph cT cA ccj cfv rmmbhnum.1 wph cA rmmbhnum.3 cjcld
      mulcomd eqtrd oveq12d eqtrd eqcomd wph cS cY cmul co cA ccj cfv cY cmul
      co cmin co cX ccj cfv c1 cS cA cmul co cmin co ccj cfv cmul co cY cmul
      co cX ccj cfv cY cmul co c1 cS cA cmul co cmin co ccj cfv cmul co wph cS
      cY cmul co cA ccj cfv cY cmul co cmin co cS cA ccj cfv cmin co cY cmul
      co cX ccj cfv c1 cS cA cmul co cmin co ccj cfv cmul co cY cmul co wph cS
      cA ccj cfv cmin co cY cmul co cS cY cmul co cA ccj cfv cY cmul co cmin
      co wph cS cA ccj cfv cY rmmbhnum.2 wph cA rmmbhnum.3 cjcld rmmbhnum.6
      subdird eqcomd wph cS cA ccj cfv cmin co cX ccj cfv c1 cS cA cmul co
      cmin co ccj cfv cmul co cY cmul wph cS cA ccj cfv cmin co cX c1 cS cA
      cmul co cmin co cmul co ccj cfv cX ccj cfv c1 cS cA cmul co cmin co ccj
      cfv cmul co wph cS cA ccj cfv cmin co cT cA cmin co ccj cfv cX c1 cS cA
      cmul co cmin co cmul co ccj cfv wph cS cA ccj cfv cmin co cT ccj cfv cA
      ccj cfv cmin co cT cA cmin co ccj cfv wph cT ccj cfv cA ccj cfv cmin co
      cS cA ccj cfv cmin co wph cT ccj cfv cS cA ccj cfv cA ccj cfv cmin
      rmmbhden.1 wph cA ccj cfv eqidd oveq12d eqcomd wph cT cA cmin co ccj cfv
      cT ccj cfv cA ccj cfv cmin co wph cT cA rmmbhnum.1 rmmbhnum.3 cjsubd
      eqcomd eqtrd wph cT cA cmin co cX c1 cS cA cmul co cmin co cmul co ccj
      rmmbhnum.7 fveq2d eqtrd wph cX c1 cS cA cmul co cmin co rmmbhnum.5 wph
      c1 cS cA cmul co wph 1cnd wph cS cA rmmbhnum.2 rmmbhnum.3 mulcld subcld
      cjmuld eqtrd oveq1d eqtrd wph cX ccj cfv c1 cS cA cmul co cmin co ccj
      cfv cY wph cX rmmbhnum.5 cjcld wph c1 cS cA cmul co cmin co wph c1 cS cA
      cmul co wph 1cnd wph cS cA rmmbhnum.2 rmmbhnum.3 mulcld subcld cjcld
      rmmbhnum.6 mul32d eqtrd oveq12d eqtrd wph c1 c1 cS cA cmul co cmin co
      ccj cfv cmul co cX ccj cfv cY cmul co c1 cS cA cmul co cmin co ccj cfv
      cmul co cmin co c1 cS cA cmul co cmin co ccj cfv cX ccj cfv cY cmul co
      c1 cS cA cmul co cmin co ccj cfv cmul co cmin co wph c1 c1 cS cA cmul co
      cmin co ccj cfv cmul co c1 cS cA cmul co cmin co ccj cfv cX ccj cfv cY
      cmul co c1 cS cA cmul co cmin co ccj cfv cmul co cmin wph c1 cS cA cmul
      co cmin co ccj cfv wph c1 cS cA cmul co cmin co wph c1 cS cA cmul co wph
      1cnd wph cS cA rmmbhnum.2 rmmbhnum.3 mulcld subcld cjcld mullidd oveq1d
      eqcomd eqtrd wph c1 cX ccj cfv cY cmul co cmin co c1 cS cA cmul co cmin
      co ccj cfv cmul co c1 c1 cS cA cmul co cmin co ccj cfv cmul co cX ccj
      cfv cY cmul co c1 cS cA cmul co cmin co ccj cfv cmul co cmin co wph c1
      cX ccj cfv cY cmul co c1 cS cA cmul co cmin co ccj cfv wph 1cnd wph cX
      ccj cfv cY wph cX rmmbhnum.5 cjcld rmmbhnum.6 mulcld wph c1 cS cA cmul
      co cmin co wph c1 cS cA cmul co wph 1cnd wph cS cA rmmbhnum.2 rmmbhnum.3
      mulcld subcld cjcld subdird eqcomd eqtrd $.
$}

${
  rmmbhiso.1 $e |- ( ph -> T e. CC ) $.
  rmmbhiso.2 $e |- ( ph -> S e. CC ) $.
  rmmbhiso.3 $e |- ( ph -> ( * ` T ) = S ) $.
  rmmbhiso.4 $e |- ( ph -> ( abs ` T ) < 1 ) $.
  rmmbhiso.5 $e |- ( ph -> X e. CC ) $.
  rmmbhiso.6 $e |- ( ph -> ( abs ` X ) < 1 ) $.
  rmmbhiso.7 $e |- ( ph -> Y e. CC ) $.
  rmmbhiso.8 $e |- ( ph -> ( abs ` Y ) < 1 ) $.
  $( The complex disk involutions preserve the pseudohyperbolic distance. $)
  rmmbhiso $p |- ( ph -> ( abs ` ( ( ( ( T - X ) / ( 1 - ( S x. X ) ) ) - ( (
    T - Y ) / ( 1 - ( S x. Y ) ) ) ) / ( 1 - ( ( * ` ( ( T - X ) / ( 1 - ( S
    x. X ) ) ) ) x. ( ( T - Y ) / ( 1 - ( S x. Y ) ) ) ) ) ) ) = ( abs ` ( ( X
    - Y ) / ( 1 - ( ( * ` X ) x. Y ) ) ) ) ) $=
    wph cT cX cmin co c1 cS cX cmul co cmin co cdiv co cT cY cmin co c1 cS cY
      cmul co cmin co cdiv co c1 cS cY cmul co cmin co c1 cS cT cX cmin co c1
      cS cX cmul co cmin co cdiv co cmul co cmin co cX cY wph cS cT cX
      rmmbhiso.1 rmmbhiso.2 rmmbhiso.3 rmmbhiso.5 rmmbhiso.4 rmmbhiso.6
      rmmbccl wph cS cT cX rmmbhiso.1 rmmbhiso.2 rmmbhiso.3 rmmbhiso.5
      rmmbhiso.4 rmmbhiso.6 rmmbclt wph cS cT cY rmmbhiso.1 rmmbhiso.2
      rmmbhiso.3 rmmbhiso.7 rmmbhiso.4 rmmbhiso.8 rmmbccl wph cS cT cY
      rmmbhiso.1 rmmbhiso.2 rmmbhiso.3 rmmbhiso.7 rmmbhiso.4 rmmbhiso.8
      rmmbclt rmmbhiso.5 rmmbhiso.6 rmmbhiso.7 rmmbhiso.8 wph c1 cS cY cmul co
      wph 1cnd wph cS cY rmmbhiso.2 rmmbhiso.7 mulcld subcld wph cS cT cY
      rmmbhiso.1 rmmbhiso.2 rmmbhiso.3 rmmbhiso.7 rmmbhiso.4 rmmbhiso.8
      rmmbcden wph c1 cS cT cX cmin co c1 cS cX cmul co cmin co cdiv co cmul
      co wph 1cnd wph cS cT cX cmin co c1 cS cX cmul co cmin co cdiv co
      rmmbhiso.2 wph cS cT cX rmmbhiso.1 rmmbhiso.2 rmmbhiso.3 rmmbhiso.5
      rmmbhiso.4 rmmbhiso.6 rmmbccl mulcld subcld wph cS cT cT cX cmin co c1
      cS cX cmul co cmin co cdiv co rmmbhiso.1 rmmbhiso.2 rmmbhiso.3 wph cS cT
      cX rmmbhiso.1 rmmbhiso.2 rmmbhiso.3 rmmbhiso.5 rmmbhiso.4 rmmbhiso.6
      rmmbccl rmmbhiso.4 wph cS cT cX rmmbhiso.1 rmmbhiso.2 rmmbhiso.3
      rmmbhiso.5 rmmbhiso.4 rmmbhiso.6 rmmbclt rmmbcden wph cT cX cmin co c1
      cS cX cmul co cmin co cdiv co cT cY cmin co c1 cS cY cmul co cmin co
      cdiv co cS cT cX cY rmmbhiso.1 rmmbhiso.2 wph cS cT cX rmmbhiso.1
      rmmbhiso.2 rmmbhiso.3 rmmbhiso.5 rmmbhiso.4 rmmbhiso.6 rmmbccl wph cS cT
      cY rmmbhiso.1 rmmbhiso.2 rmmbhiso.3 rmmbhiso.7 rmmbhiso.4 rmmbhiso.8
      rmmbccl rmmbhiso.5 rmmbhiso.7 wph cT cT cX cmin co c1 cS cX cmul co cmin
      co cdiv co cmin co c1 cS cT cX cmin co c1 cS cX cmul co cmin co cdiv co
      cmul co cmin co cdiv co cX wceq cT cT cX cmin co c1 cS cX cmul co cmin
      co cdiv co cmin co cX c1 cS cT cX cmin co c1 cS cX cmul co cmin co cdiv
      co cmul co cmin co cmul co wceq wph cS cT cX rmmbhiso.1 rmmbhiso.2
      rmmbhiso.3 rmmbhiso.5 rmmbhiso.4 rmmbhiso.6 rmmbcinv wph cT cT cX cmin
      co c1 cS cX cmul co cmin co cdiv co cmin co cX c1 cS cT cX cmin co c1 cS
      cX cmul co cmin co cdiv co cmul co cmin co wph cT cT cX cmin co c1 cS cX
      cmul co cmin co cdiv co rmmbhiso.1 wph cS cT cX rmmbhiso.1 rmmbhiso.2
      rmmbhiso.3 rmmbhiso.5 rmmbhiso.4 rmmbhiso.6 rmmbccl subcld rmmbhiso.5
      wph c1 cS cT cX cmin co c1 cS cX cmul co cmin co cdiv co cmul co wph
      1cnd wph cS cT cX cmin co c1 cS cX cmul co cmin co cdiv co rmmbhiso.2
      wph cS cT cX rmmbhiso.1 rmmbhiso.2 rmmbhiso.3 rmmbhiso.5 rmmbhiso.4
      rmmbhiso.6 rmmbccl mulcld subcld wph cS cT cT cX cmin co c1 cS cX cmul
      co cmin co cdiv co rmmbhiso.1 rmmbhiso.2 rmmbhiso.3 wph cS cT cX
      rmmbhiso.1 rmmbhiso.2 rmmbhiso.3 rmmbhiso.5 rmmbhiso.4 rmmbhiso.6
      rmmbccl rmmbhiso.4 wph cS cT cX rmmbhiso.1 rmmbhiso.2 rmmbhiso.3
      rmmbhiso.5 rmmbhiso.4 rmmbhiso.6 rmmbclt rmmbcden divmul3d mpbid wph cT
      cY cmin co c1 cS cY cmul co cmin co cdiv co cT cY cmin co c1 cS cY cmul
      co cmin co cdiv co wceq cT cY cmin co cT cY cmin co c1 cS cY cmul co
      cmin co cdiv co c1 cS cY cmul co cmin co cmul co wceq wph cT cY cmin co
      c1 cS cY cmul co cmin co cdiv co eqidd wph cT cY cmin co cT cY cmin co
      c1 cS cY cmul co cmin co cdiv co c1 cS cY cmul co cmin co wph cT cY
      rmmbhiso.1 rmmbhiso.7 subcld wph cS cT cY rmmbhiso.1 rmmbhiso.2
      rmmbhiso.3 rmmbhiso.7 rmmbhiso.4 rmmbhiso.8 rmmbccl wph c1 cS cY cmul co
      wph 1cnd wph cS cY rmmbhiso.2 rmmbhiso.7 mulcld subcld wph cS cT cY
      rmmbhiso.1 rmmbhiso.2 rmmbhiso.3 rmmbhiso.7 rmmbhiso.4 rmmbhiso.8
      rmmbcden divmul3d mpbid rmmbhnum wph cT cX cmin co c1 cS cX cmul co cmin
      co cdiv co cT cY cmin co c1 cS cY cmul co cmin co cdiv co cS cT cX cY
      rmmbhiso.1 rmmbhiso.2 wph cS cT cX rmmbhiso.1 rmmbhiso.2 rmmbhiso.3
      rmmbhiso.5 rmmbhiso.4 rmmbhiso.6 rmmbccl wph cS cT cY rmmbhiso.1
      rmmbhiso.2 rmmbhiso.3 rmmbhiso.7 rmmbhiso.4 rmmbhiso.8 rmmbccl
      rmmbhiso.5 rmmbhiso.7 wph cT cT cX cmin co c1 cS cX cmul co cmin co cdiv
      co cmin co c1 cS cT cX cmin co c1 cS cX cmul co cmin co cdiv co cmul co
      cmin co cdiv co cX wceq cT cT cX cmin co c1 cS cX cmul co cmin co cdiv
      co cmin co cX c1 cS cT cX cmin co c1 cS cX cmul co cmin co cdiv co cmul
      co cmin co cmul co wceq wph cS cT cX rmmbhiso.1 rmmbhiso.2 rmmbhiso.3
      rmmbhiso.5 rmmbhiso.4 rmmbhiso.6 rmmbcinv wph cT cT cX cmin co c1 cS cX
      cmul co cmin co cdiv co cmin co cX c1 cS cT cX cmin co c1 cS cX cmul co
      cmin co cdiv co cmul co cmin co wph cT cT cX cmin co c1 cS cX cmul co
      cmin co cdiv co rmmbhiso.1 wph cS cT cX rmmbhiso.1 rmmbhiso.2 rmmbhiso.3
      rmmbhiso.5 rmmbhiso.4 rmmbhiso.6 rmmbccl subcld rmmbhiso.5 wph c1 cS cT
      cX cmin co c1 cS cX cmul co cmin co cdiv co cmul co wph 1cnd wph cS cT
      cX cmin co c1 cS cX cmul co cmin co cdiv co rmmbhiso.2 wph cS cT cX
      rmmbhiso.1 rmmbhiso.2 rmmbhiso.3 rmmbhiso.5 rmmbhiso.4 rmmbhiso.6
      rmmbccl mulcld subcld wph cS cT cT cX cmin co c1 cS cX cmul co cmin co
      cdiv co rmmbhiso.1 rmmbhiso.2 rmmbhiso.3 wph cS cT cX rmmbhiso.1
      rmmbhiso.2 rmmbhiso.3 rmmbhiso.5 rmmbhiso.4 rmmbhiso.6 rmmbccl
      rmmbhiso.4 wph cS cT cX rmmbhiso.1 rmmbhiso.2 rmmbhiso.3 rmmbhiso.5
      rmmbhiso.4 rmmbhiso.6 rmmbclt rmmbcden divmul3d mpbid wph cT cY cmin co
      c1 cS cY cmul co cmin co cdiv co cT cY cmin co c1 cS cY cmul co cmin co
      cdiv co wceq cT cY cmin co cT cY cmin co c1 cS cY cmul co cmin co cdiv
      co c1 cS cY cmul co cmin co cmul co wceq wph cT cY cmin co c1 cS cY cmul
      co cmin co cdiv co eqidd wph cT cY cmin co cT cY cmin co c1 cS cY cmul
      co cmin co cdiv co c1 cS cY cmul co cmin co wph cT cY rmmbhiso.1
      rmmbhiso.7 subcld wph cS cT cY rmmbhiso.1 rmmbhiso.2 rmmbhiso.3
      rmmbhiso.7 rmmbhiso.4 rmmbhiso.8 rmmbccl wph c1 cS cY cmul co wph 1cnd
      wph cS cY rmmbhiso.2 rmmbhiso.7 mulcld subcld wph cS cT cY rmmbhiso.1
      rmmbhiso.2 rmmbhiso.3 rmmbhiso.7 rmmbhiso.4 rmmbhiso.8 rmmbcden divmul3d
      mpbid rmmbhiso.3 rmmbhden rmmbhcan $.
$}

${
  rmmbhreal.1 $e |- ( ph -> T e. RR ) $.
  rmmbhreal.2 $e |- ( ph -> 0 <_ T ) $.
  rmmbhreal.3 $e |- ( ph -> T < 1 ) $.
  rmmbhreal.4 $e |- ( ph -> X e. CC ) $.
  rmmbhreal.5 $e |- ( ph -> ( abs ` X ) < 1 ) $.
  rmmbhreal.6 $e |- ( ph -> Y e. CC ) $.
  rmmbhreal.7 $e |- ( ph -> ( abs ` Y ) < 1 ) $.
  $( Isometry in the real-parameter convention. $)
  rmmbhreal $p |- ( ph -> ( abs ` ( ( ( ( T - X ) / ( 1 - ( T x. X ) ) ) - ( (
    T - Y ) / ( 1 - ( T x. Y ) ) ) ) / ( 1 - ( ( * ` ( ( T - X ) / ( 1 - ( T
    x. X ) ) ) ) x. ( ( T - Y ) / ( 1 - ( T x. Y ) ) ) ) ) ) ) = ( abs ` ( ( X
    - Y ) / ( 1 - ( ( * ` X ) x. Y ) ) ) ) ) $=
    wph cT cT cX cY wph cT rmmbhreal.1 recnd wph cT rmmbhreal.1 recnd wph cT
      rmmbhreal.1 cjred wph cT cabs cfv cT c1 clt wph cT rmmbhreal.1
      rmmbhreal.2 absidd rmmbhreal.3 eqbrtrd rmmbhreal.4 rmmbhreal.5
      rmmbhreal.6 rmmbhreal.7 rmmbhiso $.
$}

${
  rmmbhpre.1 $e |- ( ph -> T e. RR ) $.
  rmmbhpre.2 $e |- ( ph -> 0 <_ T ) $.
  rmmbhpre.3 $e |- ( ph -> T < 1 ) $.
  rmmbhpre.4 $e |- ( ph -> C e. CC ) $.
  rmmbhpre.5 $e |- ( ph -> ( abs ` C ) = 1 ) $.
  rmmbhpre.6 $e |- ( ph -> X e. CC ) $.
  rmmbhpre.7 $e |- ( ph -> ( abs ` X ) < 1 ) $.
  rmmbhpre.8 $e |- ( ph -> Y e. CC ) $.
  rmmbhpre.9 $e |- ( ph -> ( abs ` Y ) < 1 ) $.
  $( Rotating first and applying a real-parameter involution is also an
    isometry. $)
  rmmbhpre $p |- ( ph -> ( abs ` ( ( ( ( T - ( C x. X ) ) / ( 1 - ( T x. ( C
    x. X ) ) ) ) - ( ( T - ( C x. Y ) ) / ( 1 - ( T x. ( C x. Y ) ) ) ) ) / (
    1 - ( ( * ` ( ( T - ( C x. X ) ) / ( 1 - ( T x. ( C x. X ) ) ) ) ) x. ( (
    T - ( C x. Y ) ) / ( 1 - ( T x. ( C x. Y ) ) ) ) ) ) ) ) = ( abs ` ( ( X -
    Y ) / ( 1 - ( ( * ` X ) x. Y ) ) ) ) ) $=
    wph cT cC cX cmul co cmin co c1 cT cC cX cmul co cmul co cmin co cdiv co
      cT cC cY cmul co cmin co c1 cT cC cY cmul co cmul co cmin co cdiv co
      cmin co c1 cT cC cX cmul co cmin co c1 cT cC cX cmul co cmul co cmin co
      cdiv co ccj cfv cT cC cY cmul co cmin co c1 cT cC cY cmul co cmul co
      cmin co cdiv co cmul co cmin co cdiv co cabs cfv cC cX cmul co cC cY
      cmul co cmin co c1 cC cX cmul co ccj cfv cC cY cmul co cmul co cmin co
      cdiv co cabs cfv cX cY cmin co c1 cX ccj cfv cY cmul co cmin co cdiv co
      cabs cfv wph cT cC cX cmul co cC cY cmul co rmmbhpre.1 rmmbhpre.2
      rmmbhpre.3 wph cC cX rmmbhpre.4 rmmbhpre.6 mulcld wph cC cX rmmbhpre.4
      rmmbhpre.5 rmmbhpre.6 rmmbhpre.7 rmblrtlt wph cC cY rmmbhpre.4
      rmmbhpre.8 mulcld wph cC cY rmmbhpre.4 rmmbhpre.5 rmmbhpre.8 rmmbhpre.9
      rmblrtlt rmmbhreal wph cC cX cY rmmbhpre.4 rmmbhpre.5 rmmbhpre.6
      rmmbhpre.7 rmmbhpre.8 rmmbhpre.9 rmmbhrot eqtrd $.
$}

${
  rmmbhsqfac.1 $e |- ( ph -> X e. CC ) $.
  rmmbhsqfac.2 $e |- ( ph -> ( abs ` X ) < 1 ) $.
  rmmbhsqfac.3 $e |- ( ph -> Y e. CC ) $.
  rmmbhsqfac.4 $e |- ( ph -> ( abs ` Y ) < 1 ) $.
  $( Factor the quotient for the two squared points by the
    difference-of-squares identity. $)
  rmmbhsqfac $p |- ( ph -> ( ( ( X ^ 2 ) - ( Y ^ 2 ) ) / ( 1 - ( ( * ` ( X ^ 2
    ) ) x. ( Y ^ 2 ) ) ) ) = ( ( ( X - -u Y ) / ( 1 - ( ( * ` X ) x. -u Y ) )
    ) x. ( ( X - Y ) / ( 1 - ( ( * ` X ) x. Y ) ) ) ) ) $=
    wph cX cY cneg cmin co c1 cX ccj cfv cY cneg cmul co cmin co cdiv co cX cY
      cmin co c1 cX ccj cfv cY cmul co cmin co cdiv co cmul co cX c2 cexp co
      cY c2 cexp co cmin co c1 cX c2 cexp co ccj cfv cY c2 cexp co cmul co
      cmin co cdiv co wph cX cY cneg cmin co c1 cX ccj cfv cY cneg cmul co
      cmin co cdiv co cX cY cmin co c1 cX ccj cfv cY cmul co cmin co cdiv co
      cmul co cX cY cneg cmin co cX cY cmin co cmul co c1 cX ccj cfv cY cneg
      cmul co cmin co c1 cX ccj cfv cY cmul co cmin co cmul co cdiv co cX c2
      cexp co cY c2 cexp co cmin co c1 cX c2 cexp co ccj cfv cY c2 cexp co
      cmul co cmin co cdiv co wph cX cY cneg cmin co c1 cX ccj cfv cY cneg
      cmul co cmin co cX cY cmin co c1 cX ccj cfv cY cmul co cmin co wph cX cY
      cneg rmmbhsqfac.1 wph cY rmmbhsqfac.3 negcld subcld wph c1 cX ccj cfv cY
      cneg cmul co wph 1cnd wph cX ccj cfv cY cneg wph cX rmmbhsqfac.1 cjcld
      wph cY rmmbhsqfac.3 negcld mulcld subcld wph cX cY rmmbhsqfac.1
      rmmbhsqfac.3 subcld wph c1 cX ccj cfv cY cmul co wph 1cnd wph cX ccj cfv
      cY wph cX rmmbhsqfac.1 cjcld rmmbhsqfac.3 mulcld subcld wph cX cY cneg
      rmmbhsqfac.1 rmmbhsqfac.2 wph cY rmmbhsqfac.3 negcld wph cY cneg cabs
      cfv cY cabs cfv c1 clt wph cY rmmbhsqfac.3 absnegd rmmbhsqfac.4 eqbrtrd
      rmmbhd wph cX cY rmmbhsqfac.1 rmmbhsqfac.2 rmmbhsqfac.3 rmmbhsqfac.4
      rmmbhd divmuldivd wph cX cY cneg cmin co cX cY cmin co cmul co cX c2
      cexp co cY c2 cexp co cmin co c1 cX ccj cfv cY cneg cmul co cmin co c1
      cX ccj cfv cY cmul co cmin co cmul co c1 cX c2 cexp co ccj cfv cY c2
      cexp co cmul co cmin co cdiv wph cX cY cneg cmin co cX cY cmin co cmul
      co cX cY caddc co cX cY cmin co cmul co cX c2 cexp co cY c2 cexp co cmin
      co wph cX cY cneg cmin co cX cY caddc co cX cY cmin co cmul wph cX cY
      rmmbhsqfac.1 rmmbhsqfac.3 subnegd oveq1d wph cX c2 cexp co cY c2 cexp co
      cmin co cX cY caddc co cX cY cmin co cmul co wph cX cc wcel cY cc wcel
      cX c2 cexp co cY c2 cexp co cmin co cX cY caddc co cX cY cmin co cmul co
      wceq rmmbhsqfac.1 rmmbhsqfac.3 cX cY subsq syl2anc eqcomd eqtrd wph c1
      cX ccj cfv cY cneg cmul co cmin co c1 cX ccj cfv cY cmul co cmin co cmul
      co c1 c2 cexp co cX ccj cfv cY cmul co c2 cexp co cmin co c1 cX c2 cexp
      co ccj cfv cY c2 cexp co cmul co cmin co wph c1 cX ccj cfv cY cneg cmul
      co cmin co c1 cX ccj cfv cY cmul co cmin co cmul co c1 cX ccj cfv cY
      cmul co caddc co c1 cX ccj cfv cY cmul co cmin co cmul co c1 c2 cexp co
      cX ccj cfv cY cmul co c2 cexp co cmin co wph c1 cX ccj cfv cY cneg cmul
      co cmin co c1 cX ccj cfv cY cmul co caddc co c1 cX ccj cfv cY cmul co
      cmin co cmul wph c1 cX ccj cfv cY cneg cmul co cmin co c1 cX ccj cfv cY
      cmul co cneg cmin co c1 cX ccj cfv cY cmul co caddc co wph cX ccj cfv cY
      cneg cmul co cX ccj cfv cY cmul co cneg c1 cmin wph cX ccj cfv cY wph cX
      rmmbhsqfac.1 cjcld rmmbhsqfac.3 mulneg2d oveq2d wph c1 cX ccj cfv cY
      cmul co wph 1cnd wph cX ccj cfv cY wph cX rmmbhsqfac.1 cjcld
      rmmbhsqfac.3 mulcld subnegd eqtrd oveq1d wph c1 c2 cexp co cX ccj cfv cY
      cmul co c2 cexp co cmin co c1 cX ccj cfv cY cmul co caddc co c1 cX ccj
      cfv cY cmul co cmin co cmul co wph c1 cc wcel cX ccj cfv cY cmul co cc
      wcel c1 c2 cexp co cX ccj cfv cY cmul co c2 cexp co cmin co c1 cX ccj
      cfv cY cmul co caddc co c1 cX ccj cfv cY cmul co cmin co cmul co wceq
      wph 1cnd wph cX ccj cfv cY wph cX rmmbhsqfac.1 cjcld rmmbhsqfac.3 mulcld
      c1 cX ccj cfv cY cmul co subsq syl2anc eqcomd eqtrd wph c1 c2 cexp co c1
      cX ccj cfv cY cmul co c2 cexp co cX c2 cexp co ccj cfv cY c2 cexp co
      cmul co cmin c1 c2 cexp co c1 wceq wph sq1 a1i wph cX ccj cfv cY cmul co
      c2 cexp co cX ccj cfv c2 cexp co cY c2 cexp co cmul co cX c2 cexp co ccj
      cfv cY c2 cexp co cmul co wph cX ccj cfv cY wph cX rmmbhsqfac.1 cjcld
      rmmbhsqfac.3 sqmuld wph cX ccj cfv c2 cexp co cX c2 cexp co ccj cfv cY
      c2 cexp co cmul wph cX c2 cexp co ccj cfv cX ccj cfv c2 cexp co wph cX
      c2 rmmbhsqfac.1 c2 cn0 wcel wph 2nn0 a1i cjexpd eqcomd oveq1d eqtrd
      oveq12d eqtrd oveq12d eqtrd eqcomd $.
  $( Squaring multiplies the pseudohyperbolic distance by the distance to the
    opposite point. $)
  rmmbhsqab $p |- ( ph -> ( abs ` ( ( ( X ^ 2 ) - ( Y ^ 2 ) ) / ( 1 - ( ( * `
    ( X ^ 2 ) ) x. ( Y ^ 2 ) ) ) ) ) = ( ( abs ` ( ( X - -u Y ) / ( 1 - ( ( *
    ` X ) x. -u Y ) ) ) ) x. ( abs ` ( ( X - Y ) / ( 1 - ( ( * ` X ) x. Y ) )
    ) ) ) ) $=
    wph cX c2 cexp co cY c2 cexp co cmin co c1 cX c2 cexp co ccj cfv cY c2
      cexp co cmul co cmin co cdiv co cabs cfv cX cY cneg cmin co c1 cX ccj
      cfv cY cneg cmul co cmin co cdiv co cX cY cmin co c1 cX ccj cfv cY cmul
      co cmin co cdiv co cmul co cabs cfv cX cY cneg cmin co c1 cX ccj cfv cY
      cneg cmul co cmin co cdiv co cabs cfv cX cY cmin co c1 cX ccj cfv cY
      cmul co cmin co cdiv co cabs cfv cmul co wph cX c2 cexp co cY c2 cexp co
      cmin co c1 cX c2 cexp co ccj cfv cY c2 cexp co cmul co cmin co cdiv co
      cX cY cneg cmin co c1 cX ccj cfv cY cneg cmul co cmin co cdiv co cX cY
      cmin co c1 cX ccj cfv cY cmul co cmin co cdiv co cmul co cabs wph cX cY
      rmmbhsqfac.1 rmmbhsqfac.2 rmmbhsqfac.3 rmmbhsqfac.4 rmmbhsqfac fveq2d
      wph cX cY cneg cmin co c1 cX ccj cfv cY cneg cmul co cmin co cdiv co cX
      cY cmin co c1 cX ccj cfv cY cmul co cmin co cdiv co wph cX cY cneg
      rmmbhsqfac.1 rmmbhsqfac.2 wph cY rmmbhsqfac.3 negcld wph cY cneg cabs
      cfv cY cabs cfv c1 clt wph cY rmmbhsqfac.3 absnegd rmmbhsqfac.4 eqbrtrd
      rmmbhcl wph cX cY rmmbhsqfac.1 rmmbhsqfac.2 rmmbhsqfac.3 rmmbhsqfac.4
      rmmbhcl absmuld eqtrd $.
  rmmbhsqpos.1 $e |- ( ph -> ( abs ` ( ( X - Y ) / ( 1 - ( ( * ` X ) x. Y ) )
    ) ) e. RR+ ) $.
  $( The extra factor is less than one, giving strict contraction when the
    original distance is positive. $)
  rmmbhsqpos $p |- ( ph -> ( abs ` ( ( ( X ^ 2 ) - ( Y ^ 2 ) ) / ( 1 - ( ( * `
    ( X ^ 2 ) ) x. ( Y ^ 2 ) ) ) ) ) < ( abs ` ( ( X - Y ) / ( 1 - ( ( * ` X )
    x. Y ) ) ) ) ) $=
    wph cX c2 cexp co cY c2 cexp co cmin co c1 cX c2 cexp co ccj cfv cY c2
      cexp co cmul co cmin co cdiv co cabs cfv cX cY cneg cmin co c1 cX ccj
      cfv cY cneg cmul co cmin co cdiv co cabs cfv cX cY cmin co c1 cX ccj cfv
      cY cmul co cmin co cdiv co cabs cfv cmul co cX cY cmin co c1 cX ccj cfv
      cY cmul co cmin co cdiv co cabs cfv clt wph cX cY rmmbhsqfac.1
      rmmbhsqfac.2 rmmbhsqfac.3 rmmbhsqfac.4 rmmbhsqab wph cX cY cneg cmin co
      c1 cX ccj cfv cY cneg cmul co cmin co cdiv co cabs cfv cX cY cmin co c1
      cX ccj cfv cY cmul co cmin co cdiv co cabs cfv cmul co c1 cX cY cmin co
      c1 cX ccj cfv cY cmul co cmin co cdiv co cabs cfv cmul co cX cY cmin co
      c1 cX ccj cfv cY cmul co cmin co cdiv co cabs cfv clt wph cX cY cneg
      cmin co c1 cX ccj cfv cY cneg cmul co cmin co cdiv co cabs cfv c1 cX cY
      cmin co c1 cX ccj cfv cY cmul co cmin co cdiv co cabs cfv wph cX cY cneg
      cmin co c1 cX ccj cfv cY cneg cmul co cmin co cdiv co wph cX cY cneg
      rmmbhsqfac.1 rmmbhsqfac.2 wph cY rmmbhsqfac.3 negcld wph cY cneg cabs
      cfv cY cabs cfv c1 clt wph cY rmmbhsqfac.3 absnegd rmmbhsqfac.4 eqbrtrd
      rmmbhcl abscld wph 1red rmmbhsqpos.1 wph cX cY cneg rmmbhsqfac.1
      rmmbhsqfac.2 wph cY rmmbhsqfac.3 negcld wph cY cneg cabs cfv cY cabs cfv
      c1 clt wph cY rmmbhsqfac.3 absnegd rmmbhsqfac.4 eqbrtrd rmmbhlt ltmul1dd
      wph cX cY cmin co c1 cX ccj cfv cY cmul co cmin co cdiv co cabs cfv wph
      cX cY cmin co c1 cX ccj cfv cY cmul co cmin co cdiv co cabs cfv wph cX
      cY cmin co c1 cX ccj cfv cY cmul co cmin co cdiv co wph cX cY
      rmmbhsqfac.1 rmmbhsqfac.2 rmmbhsqfac.3 rmmbhsqfac.4 rmmbhcl abscld recnd
      mullidd breqtrd eqbrtrd $.
$}

${
  rmmbhsq.1 $e |- ( ph -> X e. CC ) $.
  rmmbhsq.2 $e |- ( ph -> ( abs ` X ) < 1 ) $.
  rmmbhsq.3 $e |- ( ph -> Y e. CC ) $.
  rmmbhsq.4 $e |- ( ph -> ( abs ` Y ) < 1 ) $.
  rmmbhsq.5 $e |- ( ph -> X =/= Y ) $.
  $( Squaring strictly decreases the pseudohyperbolic distance between
    distinct disk points. $)
  rmmbhsq $p |- ( ph -> ( abs ` ( ( ( X ^ 2 ) - ( Y ^ 2 ) ) / ( 1 - ( ( * ` (
    X ^ 2 ) ) x. ( Y ^ 2 ) ) ) ) ) < ( abs ` ( ( X - Y ) / ( 1 - ( ( * ` X )
    x. Y ) ) ) ) ) $=
    wph cX cY rmmbhsq.1 rmmbhsq.2 rmmbhsq.3 rmmbhsq.4 wph cX cY rmmbhsq.1
      rmmbhsq.2 rmmbhsq.3 rmmbhsq.4 rmmbhsq.5 rmmbhrp rmmbhsqpos $.
$}

${
  rmmbhpost.1 $e |- ( ph -> T e. RR ) $.
  rmmbhpost.2 $e |- ( ph -> 0 <_ T ) $.
  rmmbhpost.3 $e |- ( ph -> T < 1 ) $.
  rmmbhpost.4 $e |- ( ph -> C e. CC ) $.
  rmmbhpost.5 $e |- ( ph -> ( abs ` C ) = 1 ) $.
  rmmbhpost.6 $e |- ( ph -> A e. CC ) $.
  rmmbhpost.7 $e |- ( ph -> ( abs ` A ) < 1 ) $.
  rmmbhpost.8 $e |- ( ph -> B e. CC ) $.
  rmmbhpost.9 $e |- ( ph -> ( abs ` B ) < 1 ) $.
  rmmbhpost.10 $e |- ( ph -> X e. CC ) $.
  rmmbhpost.11 $e |- ( ph -> ( abs ` X ) < 1 ) $.
  rmmbhpost.12 $e |- ( ph -> Y e. CC ) $.
  rmmbhpost.13 $e |- ( ph -> ( abs ` Y ) < 1 ) $.
  rmmbhpost.14 $e |- ( ph -> ( abs ` ( ( X - Y ) / ( 1 - ( ( * ` X ) x. Y ) )
    ) ) e. RR+ ) $.
  rmmbhpost.15 $e |- ( ph -> ( C x. A ) = ( ( T - ( X ^ 2 ) ) / ( 1 - ( T x. (
    X ^ 2 ) ) ) ) ) $.
  rmmbhpost.16 $e |- ( ph -> ( C x. B ) = ( ( T - ( Y ^ 2 ) ) / ( 1 - ( T x. (
    Y ^ 2 ) ) ) ) ) $.
  $( The strict decrease survives postcomposition by a disk involution and a
    rotation. $)
  rmmbhpost $p |- ( ph -> ( abs ` ( ( A - B ) / ( 1 - ( ( * ` A ) x. B ) ) ) )
    < ( abs ` ( ( X - Y ) / ( 1 - ( ( * ` X ) x. Y ) ) ) ) ) $=
    wph cA cB cmin co c1 cA ccj cfv cB cmul co cmin co cdiv co cabs cfv cX c2
      cexp co cY c2 cexp co cmin co c1 cX c2 cexp co ccj cfv cY c2 cexp co
      cmul co cmin co cdiv co cabs cfv cX cY cmin co c1 cX ccj cfv cY cmul co
      cmin co cdiv co cabs cfv clt wph cA cB cmin co c1 cA ccj cfv cB cmul co
      cmin co cdiv co cabs cfv cT cX c2 cexp co cmin co c1 cT cX c2 cexp co
      cmul co cmin co cdiv co cT cY c2 cexp co cmin co c1 cT cY c2 cexp co
      cmul co cmin co cdiv co cmin co c1 cT cX c2 cexp co cmin co c1 cT cX c2
      cexp co cmul co cmin co cdiv co ccj cfv cT cY c2 cexp co cmin co c1 cT
      cY c2 cexp co cmul co cmin co cdiv co cmul co cmin co cdiv co cabs cfv
      cX c2 cexp co cY c2 cexp co cmin co c1 cX c2 cexp co ccj cfv cY c2 cexp
      co cmul co cmin co cdiv co cabs cfv wph cA cB cmin co c1 cA ccj cfv cB
      cmul co cmin co cdiv co cabs cfv cC cA cmul co cC cB cmul co cmin co c1
      cC cA cmul co ccj cfv cC cB cmul co cmul co cmin co cdiv co cabs cfv cT
      cX c2 cexp co cmin co c1 cT cX c2 cexp co cmul co cmin co cdiv co cT cY
      c2 cexp co cmin co c1 cT cY c2 cexp co cmul co cmin co cdiv co cmin co
      c1 cT cX c2 cexp co cmin co c1 cT cX c2 cexp co cmul co cmin co cdiv co
      ccj cfv cT cY c2 cexp co cmin co c1 cT cY c2 cexp co cmul co cmin co
      cdiv co cmul co cmin co cdiv co cabs cfv wph cC cA cmul co cC cB cmul co
      cmin co c1 cC cA cmul co ccj cfv cC cB cmul co cmul co cmin co cdiv co
      cabs cfv cA cB cmin co c1 cA ccj cfv cB cmul co cmin co cdiv co cabs cfv
      wph cC cA cB rmmbhpost.4 rmmbhpost.5 rmmbhpost.6 rmmbhpost.7 rmmbhpost.8
      rmmbhpost.9 rmmbhrot eqcomd wph cC cA cmul co cC cB cmul co cmin co c1
      cC cA cmul co ccj cfv cC cB cmul co cmul co cmin co cdiv co cT cX c2
      cexp co cmin co c1 cT cX c2 cexp co cmul co cmin co cdiv co cT cY c2
      cexp co cmin co c1 cT cY c2 cexp co cmul co cmin co cdiv co cmin co c1
      cT cX c2 cexp co cmin co c1 cT cX c2 cexp co cmul co cmin co cdiv co ccj
      cfv cT cY c2 cexp co cmin co c1 cT cY c2 cexp co cmul co cmin co cdiv co
      cmul co cmin co cdiv co cabs wph cC cA cmul co cC cB cmul co cmin co cT
      cX c2 cexp co cmin co c1 cT cX c2 cexp co cmul co cmin co cdiv co cT cY
      c2 cexp co cmin co c1 cT cY c2 cexp co cmul co cmin co cdiv co cmin co
      c1 cC cA cmul co ccj cfv cC cB cmul co cmul co cmin co c1 cT cX c2 cexp
      co cmin co c1 cT cX c2 cexp co cmul co cmin co cdiv co ccj cfv cT cY c2
      cexp co cmin co c1 cT cY c2 cexp co cmul co cmin co cdiv co cmul co cmin
      co cdiv wph cC cA cmul co cT cX c2 cexp co cmin co c1 cT cX c2 cexp co
      cmul co cmin co cdiv co cC cB cmul co cT cY c2 cexp co cmin co c1 cT cY
      c2 cexp co cmul co cmin co cdiv co cmin rmmbhpost.15 rmmbhpost.16
      oveq12d wph cC cA cmul co ccj cfv cC cB cmul co cmul co cT cX c2 cexp co
      cmin co c1 cT cX c2 cexp co cmul co cmin co cdiv co ccj cfv cT cY c2
      cexp co cmin co c1 cT cY c2 cexp co cmul co cmin co cdiv co cmul co c1
      cmin wph cC cA cmul co ccj cfv cT cX c2 cexp co cmin co c1 cT cX c2 cexp
      co cmul co cmin co cdiv co ccj cfv cC cB cmul co cT cY c2 cexp co cmin
      co c1 cT cY c2 cexp co cmul co cmin co cdiv co cmul wph cC cA cmul co cT
      cX c2 cexp co cmin co c1 cT cX c2 cexp co cmul co cmin co cdiv co ccj
      rmmbhpost.15 fveq2d rmmbhpost.16 oveq12d oveq2d oveq12d fveq2d eqtrd wph
      cT cX c2 cexp co cY c2 cexp co rmmbhpost.1 rmmbhpost.2 rmmbhpost.3 wph
      cX rmmbhpost.10 sqcld wph cX c2 cexp co cabs cfv cX cabs cfv c2 cexp co
      c1 clt wph cX cabs cfv c2 cexp co cX c2 cexp co cabs cfv wph cX cc wcel
      cX cabs cfv c2 cexp co cX c2 cexp co cabs cfv wceq rmmbhpost.10 cX abssq
      syl eqcomd wph cX cabs cfv c2 wph cX rmmbhpost.10 abscld c2 cn wcel wph
      2nn a1i wph cX rmmbhpost.10 absge0d rmmbhpost.11 explt1d eqbrtrd wph cY
      rmmbhpost.12 sqcld wph cY c2 cexp co cabs cfv cY cabs cfv c2 cexp co c1
      clt wph cY cabs cfv c2 cexp co cY c2 cexp co cabs cfv wph cY cc wcel cY
      cabs cfv c2 cexp co cY c2 cexp co cabs cfv wceq rmmbhpost.12 cY abssq
      syl eqcomd wph cY cabs cfv c2 wph cY rmmbhpost.12 abscld c2 cn wcel wph
      2nn a1i wph cY rmmbhpost.12 absge0d rmmbhpost.13 explt1d eqbrtrd
      rmmbhreal eqtrd wph cX cY rmmbhpost.10 rmmbhpost.11 rmmbhpost.12
      rmmbhpost.13 rmmbhpost.14 rmmbhsqpos eqbrtrd $.
$}

${
  rmmbhbl.1 $e |- ( ph -> R e. RR ) $.
  rmmbhbl.2 $e |- ( ph -> 0 < R ) $.
  rmmbhbl.3 $e |- ( ph -> R < 1 ) $.
  rmmbhbl.4 $e |- ( ph -> C e. CC ) $.
  rmmbhbl.5 $e |- ( ph -> ( abs ` C ) = 1 ) $.
  rmmbhbl.6 $e |- ( ph -> X e. CC ) $.
  rmmbhbl.7 $e |- ( ph -> ( abs ` X ) < 1 ) $.
  rmmbhbl.8 $e |- ( ph -> Y e. CC ) $.
  rmmbhbl.9 $e |- ( ph -> ( abs ` Y ) < 1 ) $.
  rmmbhbl.10 $e |- ( ph -> X =/= Y ) $.
  $( The degree-two Blaschke product of the construction strictly decreases
    the pseudohyperbolic distance between distinct points. This argument does
    not require the Schwarz-Pick theorem. $)
  rmmbhbl $p |- ( ph -> ( abs ` ( ( ( X x. ( ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 +
    R ) ) - ( C x. X ) ) / ( 1 - ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) x. (
    C x. X ) ) ) ) ) - ( Y x. ( ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) - ( C
    x. Y ) ) / ( 1 - ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) x. ( C x. Y ) ) )
    ) ) ) / ( 1 - ( ( * ` ( X x. ( ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) - (
    C x. X ) ) / ( 1 - ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) x. ( C x. X ) )
    ) ) ) ) x. ( Y x. ( ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) - ( C x. Y ) )
    / ( 1 - ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) x. ( C x. Y ) ) ) ) ) ) )
    ) ) < ( abs ` ( ( X - Y ) / ( 1 - ( ( * ` X ) x. Y ) ) ) ) ) $=
    wph cX c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cX cmul co cmin
      co c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cX cmul co cmul
      co cmin co cdiv co cmul co cY c2 cR csqrt cfv cmul co c1 cR caddc co
      cdiv co cC cY cmul co cmin co c1 c2 cR csqrt cfv cmul co c1 cR caddc co
      cdiv co cC cY cmul co cmul co cmin co cdiv co cmul co cmin co c1 cX c2
      cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cX cmul co cmin co c1 c2
      cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cX cmul co cmul co cmin
      co cdiv co cmul co ccj cfv cY c2 cR csqrt cfv cmul co c1 cR caddc co
      cdiv co cC cY cmul co cmin co c1 c2 cR csqrt cfv cmul co c1 cR caddc co
      cdiv co cC cY cmul co cmul co cmin co cdiv co cmul co cmul co cmin co
      cdiv co cabs cfv cR csqrt cfv cC cX cmul co cmin co c1 cR csqrt cfv cC
      cX cmul co cmul co cmin co cdiv co cR csqrt cfv cC cY cmul co cmin co c1
      cR csqrt cfv cC cY cmul co cmul co cmin co cdiv co cmin co c1 cR csqrt
      cfv cC cX cmul co cmin co c1 cR csqrt cfv cC cX cmul co cmul co cmin co
      cdiv co ccj cfv cR csqrt cfv cC cY cmul co cmin co c1 cR csqrt cfv cC cY
      cmul co cmul co cmin co cdiv co cmul co cmin co cdiv co cabs cfv cX cY
      cmin co c1 cX ccj cfv cY cmul co cmin co cdiv co cabs cfv clt wph cX c2
      cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cX cmul co cmin co c1 c2
      cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cX cmul co cmul co cmin
      co cdiv co cmul co cY c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC
      cY cmul co cmin co c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC
      cY cmul co cmul co cmin co cdiv co cmul co cC cR cR csqrt cfv cC cX cmul
      co cmin co c1 cR csqrt cfv cC cX cmul co cmul co cmin co cdiv co cR
      csqrt cfv cC cY cmul co cmin co c1 cR csqrt cfv cC cY cmul co cmul co
      cmin co cdiv co rmmbhbl.1 wph cc0 cR wph 0red rmmbhbl.1 rmmbhbl.2 ltled
      rmmbhbl.3 rmmbhbl.4 rmmbhbl.5 wph cC c2 cR csqrt cfv cmul co c1 cR caddc
      co cdiv co cX wph cR rmmbhbl.1 rmmbhbl.2 rmmbhbl.3 rmrtre wph cc0 c2 cR
      csqrt cfv cmul co c1 cR caddc co cdiv co wph 0red wph cR rmmbhbl.1
      rmmbhbl.2 rmmbhbl.3 rmrtre wph cR rmmbhbl.1 rmmbhbl.2 rmmbhbl.3 rmrtpos
      ltled wph cR rmmbhbl.1 rmmbhbl.2 rmmbhbl.3 rmrate rmmbhbl.4 rmmbhbl.5
      rmmbhbl.6 rmmbhbl.7 rmblcl wph cC c2 cR csqrt cfv cmul co c1 cR caddc co
      cdiv co cX wph cR rmmbhbl.1 rmmbhbl.2 rmmbhbl.3 rmrtre wph cc0 c2 cR
      csqrt cfv cmul co c1 cR caddc co cdiv co wph 0red wph cR rmmbhbl.1
      rmmbhbl.2 rmmbhbl.3 rmrtre wph cR rmmbhbl.1 rmmbhbl.2 rmmbhbl.3 rmrtpos
      ltled wph cR rmmbhbl.1 rmmbhbl.2 rmmbhbl.3 rmrate rmmbhbl.4 rmmbhbl.5
      rmmbhbl.6 rmmbhbl.7 rmbldisk wph cC c2 cR csqrt cfv cmul co c1 cR caddc
      co cdiv co cY wph cR rmmbhbl.1 rmmbhbl.2 rmmbhbl.3 rmrtre wph cc0 c2 cR
      csqrt cfv cmul co c1 cR caddc co cdiv co wph 0red wph cR rmmbhbl.1
      rmmbhbl.2 rmmbhbl.3 rmrtre wph cR rmmbhbl.1 rmmbhbl.2 rmmbhbl.3 rmrtpos
      ltled wph cR rmmbhbl.1 rmmbhbl.2 rmmbhbl.3 rmrate rmmbhbl.4 rmmbhbl.5
      rmmbhbl.8 rmmbhbl.9 rmblcl wph cC c2 cR csqrt cfv cmul co c1 cR caddc co
      cdiv co cY wph cR rmmbhbl.1 rmmbhbl.2 rmmbhbl.3 rmrtre wph cc0 c2 cR
      csqrt cfv cmul co c1 cR caddc co cdiv co wph 0red wph cR rmmbhbl.1
      rmmbhbl.2 rmmbhbl.3 rmrtre wph cR rmmbhbl.1 rmmbhbl.2 rmmbhbl.3 rmrtpos
      ltled wph cR rmmbhbl.1 rmmbhbl.2 rmmbhbl.3 rmrate rmmbhbl.4 rmmbhbl.5
      rmmbhbl.8 rmmbhbl.9 rmbldisk wph cC cR csqrt cfv cX wph cR rmmbhbl.1
      rmmbhbl.2 rmmbhbl.3 rmrtsqre wph cc0 cR csqrt cfv wph 0red wph cR
      rmmbhbl.1 rmmbhbl.2 rmmbhbl.3 rmrtsqre wph cR rmmbhbl.1 rmmbhbl.2
      rmmbhbl.3 rmrtsqpos ltled wph cR rmmbhbl.1 rmmbhbl.2 rmmbhbl.3 rmrtsqlt
      rmmbhbl.4 rmmbhbl.5 rmmbhbl.6 rmmbhbl.7 rmblmcl wph cC cR csqrt cfv cX
      wph cR rmmbhbl.1 rmmbhbl.2 rmmbhbl.3 rmrtsqre wph cc0 cR csqrt cfv wph
      0red wph cR rmmbhbl.1 rmmbhbl.2 rmmbhbl.3 rmrtsqre wph cR rmmbhbl.1
      rmmbhbl.2 rmmbhbl.3 rmrtsqpos ltled wph cR rmmbhbl.1 rmmbhbl.2 rmmbhbl.3
      rmrtsqlt rmmbhbl.4 rmmbhbl.5 rmmbhbl.6 rmmbhbl.7 rmblmlt wph cC cR csqrt
      cfv cY wph cR rmmbhbl.1 rmmbhbl.2 rmmbhbl.3 rmrtsqre wph cc0 cR csqrt
      cfv wph 0red wph cR rmmbhbl.1 rmmbhbl.2 rmmbhbl.3 rmrtsqre wph cR
      rmmbhbl.1 rmmbhbl.2 rmmbhbl.3 rmrtsqpos ltled wph cR rmmbhbl.1 rmmbhbl.2
      rmmbhbl.3 rmrtsqlt rmmbhbl.4 rmmbhbl.5 rmmbhbl.8 rmmbhbl.9 rmblmcl wph
      cC cR csqrt cfv cY wph cR rmmbhbl.1 rmmbhbl.2 rmmbhbl.3 rmrtsqre wph cc0
      cR csqrt cfv wph 0red wph cR rmmbhbl.1 rmmbhbl.2 rmmbhbl.3 rmrtsqre wph
      cR rmmbhbl.1 rmmbhbl.2 rmmbhbl.3 rmrtsqpos ltled wph cR rmmbhbl.1
      rmmbhbl.2 rmmbhbl.3 rmrtsqlt rmmbhbl.4 rmmbhbl.5 rmmbhbl.8 rmmbhbl.9
      rmblmlt wph cR csqrt cfv cC cX cmul co cmin co c1 cR csqrt cfv cC cX
      cmul co cmul co cmin co cdiv co cR csqrt cfv cC cY cmul co cmin co c1 cR
      csqrt cfv cC cY cmul co cmul co cmin co cdiv co cmin co c1 cR csqrt cfv
      cC cX cmul co cmin co c1 cR csqrt cfv cC cX cmul co cmul co cmin co cdiv
      co ccj cfv cR csqrt cfv cC cY cmul co cmin co c1 cR csqrt cfv cC cY cmul
      co cmul co cmin co cdiv co cmul co cmin co cdiv co cabs cfv cX cY cmin
      co c1 cX ccj cfv cY cmul co cmin co cdiv co cabs cfv crp wph cC cR csqrt
      cfv cX cY wph cR rmmbhbl.1 rmmbhbl.2 rmmbhbl.3 rmrtsqre wph cc0 cR csqrt
      cfv wph 0red wph cR rmmbhbl.1 rmmbhbl.2 rmmbhbl.3 rmrtsqre wph cR
      rmmbhbl.1 rmmbhbl.2 rmmbhbl.3 rmrtsqpos ltled wph cR rmmbhbl.1 rmmbhbl.2
      rmmbhbl.3 rmrtsqlt rmmbhbl.4 rmmbhbl.5 rmmbhbl.6 rmmbhbl.7 rmmbhbl.8
      rmmbhbl.9 rmmbhpre wph cX cY rmmbhbl.6 rmmbhbl.7 rmmbhbl.8 rmmbhbl.9
      rmmbhbl.10 rmmbhrp eqeltrd wph cC cR cX rmmbhbl.1 rmmbhbl.2 rmmbhbl.3
      rmmbhbl.4 rmmbhbl.5 rmmbhbl.6 rmmbhbl.7 rmblfac wph cC cR cY rmmbhbl.1
      rmmbhbl.2 rmmbhbl.3 rmmbhbl.4 rmmbhbl.5 rmmbhbl.8 rmmbhbl.9 rmblfac
      rmmbhpost wph cC cR csqrt cfv cX cY wph cR rmmbhbl.1 rmmbhbl.2 rmmbhbl.3
      rmrtsqre wph cc0 cR csqrt cfv wph 0red wph cR rmmbhbl.1 rmmbhbl.2
      rmmbhbl.3 rmrtsqre wph cR rmmbhbl.1 rmmbhbl.2 rmmbhbl.3 rmrtsqpos ltled
      wph cR rmmbhbl.1 rmmbhbl.2 rmmbhbl.3 rmrtsqlt rmmbhbl.4 rmmbhbl.5
      rmmbhbl.6 rmmbhbl.7 rmmbhbl.8 rmmbhbl.9 rmmbhpre breqtrd $.
$}

${
  rmmbhbn.1 $e |- ( ph -> ( A x. ( ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) - (
    C x. A ) ) / ( 1 - ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) x. ( C x. A ) )
    ) ) ) =/= ( B x. ( ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) - ( C x. B ) )
    / ( 1 - ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) x. ( C x. B ) ) ) ) ) ) $.
  $( Points with different images are distinct. $)
  rmmbhbn $p |- ( ph -> A =/= B ) $=
    wph cA c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cA cmul co cmin
      co c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cA cmul co cmul
      co cmin co cdiv co cmul co cB c2 cR csqrt cfv cmul co c1 cR caddc co
      cdiv co cC cB cmul co cmin co c1 c2 cR csqrt cfv cmul co c1 cR caddc co
      cdiv co cC cB cmul co cmul co cmin co cdiv co cmul co wne cA cB wne
      rmmbhbn.1 cA cB cA c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cA
      cmul co cmin co c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cA
      cmul co cmul co cmin co cdiv co cmul co cB c2 cR csqrt cfv cmul co c1 cR
      caddc co cdiv co cC cB cmul co cmin co c1 c2 cR csqrt cfv cmul co c1 cR
      caddc co cdiv co cC cB cmul co cmul co cmin co cdiv co cmul co cA cB
      wceq cA cB c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cA cmul co
      cmin co c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cA cmul co
      cmul co cmin co cdiv co c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co
      cC cB cmul co cmin co c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co
      cC cB cmul co cmul co cmin co cdiv co cmul cA cB wceq id cA cB wceq c2
      cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cA cmul co cmin co c2 cR
      csqrt cfv cmul co c1 cR caddc co cdiv co cC cB cmul co cmin co c1 c2 cR
      csqrt cfv cmul co c1 cR caddc co cdiv co cC cA cmul co cmul co cmin co
      c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cB cmul co cmul co
      cmin co cdiv cA cB wceq cC cA cmul co cC cB cmul co c2 cR csqrt cfv cmul
      co c1 cR caddc co cdiv co cmin cA cB wceq cA cB cC cmul cA cB wceq id
      oveq2d oveq2d cA cB wceq c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co
      cC cA cmul co cmul co c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC
      cB cmul co cmul co c1 cmin cA cB wceq cC cA cmul co cC cB cmul co c2 cR
      csqrt cfv cmul co c1 cR caddc co cdiv co cmul cA cB wceq cA cB cC cmul
      cA cB wceq id oveq2d oveq2d oveq2d oveq12d oveq12d necon3i syl $.
$}

${
  rmmbhgain.1 $e |- ( ph -> R e. RR ) $.
  rmmbhgain.2 $e |- ( ph -> 0 < R ) $.
  rmmbhgain.3 $e |- ( ph -> R < 1 ) $.
  rmmbhgain.4 $e |- ( ph -> C e. CC ) $.
  rmmbhgain.5 $e |- ( ph -> ( abs ` C ) = 1 ) $.
  rmmbhgain.6 $e |- ( ph -> W e. CC ) $.
  rmmbhgain.7 $e |- ( ph -> ( abs ` W ) < 1 ) $.
  rmmbhgain.8 $e |- ( ph -> Y e. CC ) $.
  rmmbhgain.9 $e |- ( ph -> ( Y ^ 2 ) = ( ( R - ( C x. W ) ) / ( 1 - ( R x. (
    C x. W ) ) ) ) ) $.
  rmmbhgain.10 $e |- ( ph -> V e. CC ) $.
  rmmbhgain.11 $e |- ( ph -> ( abs ` V ) < 1 ) $.
  rmmbhgain.12 $e |- ( ph -> X e. CC ) $.
  rmmbhgain.13 $e |- ( ph -> ( X ^ 2 ) = ( ( R - ( C x. V ) ) / ( 1 - ( R x. (
    C x. V ) ) ) ) ) $.
  rmmbhgain.14 $e |- ( ph -> W =/= V ) $.
  $( For distinct inputs any two lifted points are strictly farther apart in
    the pseudohyperbolic distance. This applies to every branch of the square
    root. $)
  rmmbhgain $p |- ( ph -> ( abs ` ( ( W - V ) / ( 1 - ( ( * ` W ) x. V ) ) ) )
    < ( abs ` ( ( ( ( * ` C ) x. ( ( ( sqrt ` R ) - Y ) / ( 1 - ( ( sqrt ` R )
    x. Y ) ) ) ) - ( ( * ` C ) x. ( ( ( sqrt ` R ) - X ) / ( 1 - ( ( sqrt ` R
    ) x. X ) ) ) ) ) / ( 1 - ( ( * ` ( ( * ` C ) x. ( ( ( sqrt ` R ) - Y ) / (
    1 - ( ( sqrt ` R ) x. Y ) ) ) ) ) x. ( ( * ` C ) x. ( ( ( sqrt ` R ) - X )
    / ( 1 - ( ( sqrt ` R ) x. X ) ) ) ) ) ) ) ) ) $=
    wph cW cV cmin co c1 cW ccj cfv cV cmul co cmin co cdiv co cabs cfv cC ccj
      cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co
      cmul co c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR
      csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co
      cmul co cmin co c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cC
      ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv
      co cmul co cmul co cmul co cmin co cdiv co cmul co cC ccj cfv cR csqrt
      cfv cX cmin co c1 cR csqrt cfv cX cmul co cmin co cdiv co cmul co c2 cR
      csqrt cfv cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR csqrt cfv cX
      cmin co c1 cR csqrt cfv cX cmul co cmin co cdiv co cmul co cmul co cmin
      co c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR
      csqrt cfv cX cmin co c1 cR csqrt cfv cX cmul co cmin co cdiv co cmul co
      cmul co cmul co cmin co cdiv co cmul co cmin co c1 cC ccj cfv cR csqrt
      cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co c2 cR
      csqrt cfv cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR csqrt cfv cY
      cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co cmul co cmin
      co c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR
      csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co
      cmul co cmul co cmin co cdiv co cmul co ccj cfv cC ccj cfv cR csqrt cfv
      cX cmin co c1 cR csqrt cfv cX cmul co cmin co cdiv co cmul co c2 cR
      csqrt cfv cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR csqrt cfv cX
      cmin co c1 cR csqrt cfv cX cmul co cmin co cdiv co cmul co cmul co cmin
      co c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR
      csqrt cfv cX cmin co c1 cR csqrt cfv cX cmul co cmin co cdiv co cmul co
      cmul co cmul co cmin co cdiv co cmul co cmul co cmin co cdiv co cabs cfv
      cC ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co
      cdiv co cmul co cC ccj cfv cR csqrt cfv cX cmin co c1 cR csqrt cfv cX
      cmul co cmin co cdiv co cmul co cmin co c1 cC ccj cfv cR csqrt cfv cY
      cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co ccj cfv cC
      ccj cfv cR csqrt cfv cX cmin co c1 cR csqrt cfv cX cmul co cmin co cdiv
      co cmul co cmul co cmin co cdiv co cabs cfv clt wph cC ccj cfv cR csqrt
      cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co c2 cR
      csqrt cfv cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR csqrt cfv cY
      cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co cmul co cmin
      co c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR
      csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co
      cmul co cmul co cmin co cdiv co cmul co cC ccj cfv cR csqrt cfv cX cmin
      co c1 cR csqrt cfv cX cmul co cmin co cdiv co cmul co c2 cR csqrt cfv
      cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR csqrt cfv cX cmin co c1
      cR csqrt cfv cX cmul co cmin co cdiv co cmul co cmul co cmin co c1 c2 cR
      csqrt cfv cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR csqrt cfv cX
      cmin co c1 cR csqrt cfv cX cmul co cmin co cdiv co cmul co cmul co cmul
      co cmin co cdiv co cmul co cmin co c1 cC ccj cfv cR csqrt cfv cY cmin co
      c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co c2 cR csqrt cfv cmul
      co c1 cR caddc co cdiv co cC cC ccj cfv cR csqrt cfv cY cmin co c1 cR
      csqrt cfv cY cmul co cmin co cdiv co cmul co cmul co cmin co c1 c2 cR
      csqrt cfv cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR csqrt cfv cY
      cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co cmul co cmul
      co cmin co cdiv co cmul co ccj cfv cC ccj cfv cR csqrt cfv cX cmin co c1
      cR csqrt cfv cX cmul co cmin co cdiv co cmul co c2 cR csqrt cfv cmul co
      c1 cR caddc co cdiv co cC cC ccj cfv cR csqrt cfv cX cmin co c1 cR csqrt
      cfv cX cmul co cmin co cdiv co cmul co cmul co cmin co c1 c2 cR csqrt
      cfv cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR csqrt cfv cX cmin co
      c1 cR csqrt cfv cX cmul co cmin co cdiv co cmul co cmul co cmul co cmin
      co cdiv co cmul co cmul co cmin co cdiv co cabs cfv cW cV cmin co c1 cW
      ccj cfv cV cmul co cmin co cdiv co cabs cfv wph cC ccj cfv cR csqrt cfv
      cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co c2 cR
      csqrt cfv cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR csqrt cfv cY
      cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co cmul co cmin
      co c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR
      csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co
      cmul co cmul co cmin co cdiv co cmul co cC ccj cfv cR csqrt cfv cX cmin
      co c1 cR csqrt cfv cX cmul co cmin co cdiv co cmul co c2 cR csqrt cfv
      cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR csqrt cfv cX cmin co c1
      cR csqrt cfv cX cmul co cmin co cdiv co cmul co cmul co cmin co c1 c2 cR
      csqrt cfv cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR csqrt cfv cX
      cmin co c1 cR csqrt cfv cX cmul co cmin co cdiv co cmul co cmul co cmul
      co cmin co cdiv co cmul co cmin co c1 cC ccj cfv cR csqrt cfv cY cmin co
      c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co c2 cR csqrt cfv cmul
      co c1 cR caddc co cdiv co cC cC ccj cfv cR csqrt cfv cY cmin co c1 cR
      csqrt cfv cY cmul co cmin co cdiv co cmul co cmul co cmin co c1 c2 cR
      csqrt cfv cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR csqrt cfv cY
      cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co cmul co cmul
      co cmin co cdiv co cmul co ccj cfv cC ccj cfv cR csqrt cfv cX cmin co c1
      cR csqrt cfv cX cmul co cmin co cdiv co cmul co c2 cR csqrt cfv cmul co
      c1 cR caddc co cdiv co cC cC ccj cfv cR csqrt cfv cX cmin co c1 cR csqrt
      cfv cX cmul co cmin co cdiv co cmul co cmul co cmin co c1 c2 cR csqrt
      cfv cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR csqrt cfv cX cmin co
      c1 cR csqrt cfv cX cmul co cmin co cdiv co cmul co cmul co cmul co cmin
      co cdiv co cmul co cmul co cmin co cdiv co cW cV cmin co c1 cW ccj cfv
      cV cmul co cmin co cdiv co cabs wph cC ccj cfv cR csqrt cfv cY cmin co
      c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co c2 cR csqrt cfv cmul
      co c1 cR caddc co cdiv co cC cC ccj cfv cR csqrt cfv cY cmin co c1 cR
      csqrt cfv cY cmul co cmin co cdiv co cmul co cmul co cmin co c1 c2 cR
      csqrt cfv cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR csqrt cfv cY
      cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co cmul co cmul
      co cmin co cdiv co cmul co cC ccj cfv cR csqrt cfv cX cmin co c1 cR
      csqrt cfv cX cmul co cmin co cdiv co cmul co c2 cR csqrt cfv cmul co c1
      cR caddc co cdiv co cC cC ccj cfv cR csqrt cfv cX cmin co c1 cR csqrt
      cfv cX cmul co cmin co cdiv co cmul co cmul co cmin co c1 c2 cR csqrt
      cfv cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR csqrt cfv cX cmin co
      c1 cR csqrt cfv cX cmul co cmin co cdiv co cmul co cmul co cmul co cmin
      co cdiv co cmul co cmin co cW cV cmin co c1 cC ccj cfv cR csqrt cfv cY
      cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co c2 cR csqrt
      cfv cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR csqrt cfv cY cmin co
      c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co cmul co cmin co c1 c2
      cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR csqrt cfv
      cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co cmul co
      cmul co cmin co cdiv co cmul co ccj cfv cC ccj cfv cR csqrt cfv cX cmin
      co c1 cR csqrt cfv cX cmul co cmin co cdiv co cmul co c2 cR csqrt cfv
      cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR csqrt cfv cX cmin co c1
      cR csqrt cfv cX cmul co cmin co cdiv co cmul co cmul co cmin co c1 c2 cR
      csqrt cfv cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR csqrt cfv cX
      cmin co c1 cR csqrt cfv cX cmul co cmin co cdiv co cmul co cmul co cmul
      co cmin co cdiv co cmul co cmul co cmin co c1 cW ccj cfv cV cmul co cmin
      co cdiv wph cC ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul
      co cmin co cdiv co cmul co c2 cR csqrt cfv cmul co c1 cR caddc co cdiv
      co cC cC ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin
      co cdiv co cmul co cmul co cmin co c1 c2 cR csqrt cfv cmul co c1 cR
      caddc co cdiv co cC cC ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv
      cY cmul co cmin co cdiv co cmul co cmul co cmul co cmin co cdiv co cmul
      co cW cC ccj cfv cR csqrt cfv cX cmin co c1 cR csqrt cfv cX cmul co cmin
      co cdiv co cmul co c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cC
      ccj cfv cR csqrt cfv cX cmin co c1 cR csqrt cfv cX cmul co cmin co cdiv
      co cmul co cmul co cmin co c1 c2 cR csqrt cfv cmul co c1 cR caddc co
      cdiv co cC cC ccj cfv cR csqrt cfv cX cmin co c1 cR csqrt cfv cX cmul co
      cmin co cdiv co cmul co cmul co cmul co cmin co cdiv co cmul co cV cmin
      wph cC cR cW cY rmmbhgain.1 rmmbhgain.2 rmmbhgain.3 rmmbhgain.4
      rmmbhgain.5 rmmbhgain.6 rmmbhgain.7 rmmbhgain.8 rmmbhgain.9 rmmbri wph
      cC cR cV cX rmmbhgain.1 rmmbhgain.2 rmmbhgain.3 rmmbhgain.4 rmmbhgain.5
      rmmbhgain.10 rmmbhgain.11 rmmbhgain.12 rmmbhgain.13 rmmbri oveq12d wph
      cC ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co
      cdiv co cmul co c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cC ccj
      cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co
      cmul co cmul co cmin co c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv
      co cC cC ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin
      co cdiv co cmul co cmul co cmul co cmin co cdiv co cmul co ccj cfv cC
      ccj cfv cR csqrt cfv cX cmin co c1 cR csqrt cfv cX cmul co cmin co cdiv
      co cmul co c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cC ccj cfv
      cR csqrt cfv cX cmin co c1 cR csqrt cfv cX cmul co cmin co cdiv co cmul
      co cmul co cmin co c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC
      cC ccj cfv cR csqrt cfv cX cmin co c1 cR csqrt cfv cX cmul co cmin co
      cdiv co cmul co cmul co cmul co cmin co cdiv co cmul co cmul co cW ccj
      cfv cV cmul co c1 cmin wph cC ccj cfv cR csqrt cfv cY cmin co c1 cR
      csqrt cfv cY cmul co cmin co cdiv co cmul co c2 cR csqrt cfv cmul co c1
      cR caddc co cdiv co cC cC ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt
      cfv cY cmul co cmin co cdiv co cmul co cmul co cmin co c1 c2 cR csqrt
      cfv cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR csqrt cfv cY cmin co
      c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co cmul co cmul co cmin
      co cdiv co cmul co ccj cfv cW ccj cfv cC ccj cfv cR csqrt cfv cX cmin co
      c1 cR csqrt cfv cX cmul co cmin co cdiv co cmul co c2 cR csqrt cfv cmul
      co c1 cR caddc co cdiv co cC cC ccj cfv cR csqrt cfv cX cmin co c1 cR
      csqrt cfv cX cmul co cmin co cdiv co cmul co cmul co cmin co c1 c2 cR
      csqrt cfv cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR csqrt cfv cX
      cmin co c1 cR csqrt cfv cX cmul co cmin co cdiv co cmul co cmul co cmul
      co cmin co cdiv co cmul co cV cmul wph cC ccj cfv cR csqrt cfv cY cmin
      co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co c2 cR csqrt cfv
      cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR csqrt cfv cY cmin co c1
      cR csqrt cfv cY cmul co cmin co cdiv co cmul co cmul co cmin co c1 c2 cR
      csqrt cfv cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR csqrt cfv cY
      cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co cmul co cmul
      co cmin co cdiv co cmul co cW ccj wph cC cR cW cY rmmbhgain.1
      rmmbhgain.2 rmmbhgain.3 rmmbhgain.4 rmmbhgain.5 rmmbhgain.6 rmmbhgain.7
      rmmbhgain.8 rmmbhgain.9 rmmbri fveq2d wph cC cR cV cX rmmbhgain.1
      rmmbhgain.2 rmmbhgain.3 rmmbhgain.4 rmmbhgain.5 rmmbhgain.10
      rmmbhgain.11 rmmbhgain.12 rmmbhgain.13 rmmbri oveq12d oveq2d oveq12d
      fveq2d eqcomd wph cC cR cC ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt
      cfv cY cmul co cmin co cdiv co cmul co cC ccj cfv cR csqrt cfv cX cmin
      co c1 cR csqrt cfv cX cmul co cmin co cdiv co cmul co rmmbhgain.1
      rmmbhgain.2 rmmbhgain.3 rmmbhgain.4 rmmbhgain.5 wph cC cR cW cY
      rmmbhgain.1 rmmbhgain.2 rmmbhgain.3 rmmbhgain.4 rmmbhgain.5 rmmbhgain.6
      rmmbhgain.7 rmmbhgain.8 rmmbhgain.9 rmmbqcl wph cC cR cW cY rmmbhgain.1
      rmmbhgain.2 rmmbhgain.3 rmmbhgain.4 rmmbhgain.5 rmmbhgain.6 rmmbhgain.7
      rmmbhgain.8 rmmbhgain.9 rmmbqlt wph cC cR cV cX rmmbhgain.1 rmmbhgain.2
      rmmbhgain.3 rmmbhgain.4 rmmbhgain.5 rmmbhgain.10 rmmbhgain.11
      rmmbhgain.12 rmmbhgain.13 rmmbqcl wph cC cR cV cX rmmbhgain.1
      rmmbhgain.2 rmmbhgain.3 rmmbhgain.4 rmmbhgain.5 rmmbhgain.10
      rmmbhgain.11 rmmbhgain.12 rmmbhgain.13 rmmbqlt wph cC ccj cfv cR csqrt
      cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co cC ccj
      cfv cR csqrt cfv cX cmin co c1 cR csqrt cfv cX cmul co cmin co cdiv co
      cmul co cC cR wph cC ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY
      cmul co cmin co cdiv co cmul co c2 cR csqrt cfv cmul co c1 cR caddc co
      cdiv co cC cC ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co
      cmin co cdiv co cmul co cmul co cmin co c1 c2 cR csqrt cfv cmul co c1 cR
      caddc co cdiv co cC cC ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv
      cY cmul co cmin co cdiv co cmul co cmul co cmul co cmin co cdiv co cmul
      co cV cC ccj cfv cR csqrt cfv cX cmin co c1 cR csqrt cfv cX cmul co cmin
      co cdiv co cmul co c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cC
      ccj cfv cR csqrt cfv cX cmin co c1 cR csqrt cfv cX cmul co cmin co cdiv
      co cmul co cmul co cmin co c1 c2 cR csqrt cfv cmul co c1 cR caddc co
      cdiv co cC cC ccj cfv cR csqrt cfv cX cmin co c1 cR csqrt cfv cX cmul co
      cmin co cdiv co cmul co cmul co cmul co cmin co cdiv co cmul co wph cC
      ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv
      co cmul co c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cC ccj cfv
      cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul
      co cmul co cmin co c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC
      cC ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co
      cdiv co cmul co cmul co cmul co cmin co cdiv co cmul co cW cV wph cC cR
      cW cY rmmbhgain.1 rmmbhgain.2 rmmbhgain.3 rmmbhgain.4 rmmbhgain.5
      rmmbhgain.6 rmmbhgain.7 rmmbhgain.8 rmmbhgain.9 rmmbri rmmbhgain.14
      eqnetrd wph cC ccj cfv cR csqrt cfv cX cmin co c1 cR csqrt cfv cX cmul
      co cmin co cdiv co cmul co c2 cR csqrt cfv cmul co c1 cR caddc co cdiv
      co cC cC ccj cfv cR csqrt cfv cX cmin co c1 cR csqrt cfv cX cmul co cmin
      co cdiv co cmul co cmul co cmin co c1 c2 cR csqrt cfv cmul co c1 cR
      caddc co cdiv co cC cC ccj cfv cR csqrt cfv cX cmin co c1 cR csqrt cfv
      cX cmul co cmin co cdiv co cmul co cmul co cmul co cmin co cdiv co cmul
      co cV wph cC cR cV cX rmmbhgain.1 rmmbhgain.2 rmmbhgain.3 rmmbhgain.4
      rmmbhgain.5 rmmbhgain.10 rmmbhgain.11 rmmbhgain.12 rmmbhgain.13 rmmbri
      eqcomd neeqtrd rmmbhbn rmmbhbl eqbrtrd $.
$}

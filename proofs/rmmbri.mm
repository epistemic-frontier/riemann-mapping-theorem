  $( The inverse lift of the degree-two disk map. Y is an arbitrary value of a
    square-root branch, constrained only by its square. No analytic branch is
    postulated or inferred here. $)
${
  rmmbsqin.1 $e |- ( ph -> Y e. CC ) $.
  rmmbsqin.2 $e |- ( ph -> ( Y ^ 2 ) = X ) $.
  rmmbsqin.3 $e |- ( ph -> ( abs ` X ) < 1 ) $.
  $( Every square root of a point of the disk still belongs to the disk. $)
  rmmbsqin $p |- ( ph -> ( abs ` Y ) < 1 ) $=
    wph cY cabs cfv c1 clt wbr cY cabs cfv c2 cexp co c1 c2 cexp co clt wbr
      wph cY cabs cfv c2 cexp co c1 c1 c2 cexp co clt wph cY cabs cfv c2 cexp
      co cX cabs cfv c1 clt wph cY cabs cfv c2 cexp co cY c2 cexp co cabs cfv
      cX cabs cfv wph cY cc wcel cY cabs cfv c2 cexp co cY c2 cexp co cabs cfv
      wceq rmmbsqin.1 cY abssq syl wph cY c2 cexp co cX cabs rmmbsqin.2 fveq2d
      eqtrd rmmbsqin.3 eqbrtrd wph c1 c2 cexp co c1 c1 c2 cexp co c1 wceq wph
      sq1 a1i eqcomd breqtrd wph cY cabs cfv c1 wph cY rmmbsqin.1 abscld wph
      1red wph cY rmmbsqin.1 absge0d cc0 c1 cle wbr wph 0le1 a1i lt2sqd mpbird
      $.
$}

${
  rmmbunit.1 $e |- ( ph -> C e. CC ) $.
  rmmbunit.2 $e |- ( ph -> ( abs ` C ) = 1 ) $.
  $( A unit direction is nonzero. $)
  rmmbunit $p |- ( ph -> C =/= 0 ) $=
    wph cC cc0 wne cc0 cC cabs cfv clt wbr wph cc0 c1 cC cabs cfv clt cc0 c1
      clt wbr wph 0lt1 a1i wph cC cabs cfv c1 rmmbunit.2 eqcomd breqtrd wph cC
      cc wcel cC cc0 wne cc0 cC cabs cfv clt wbr wb rmmbunit.1 cC absgt0 syl
      mpbird $.
  $( The product of a unit direction and its conjugate is one. $)
  rmmbprod $p |- ( ph -> ( C x. ( * ` C ) ) = 1 ) $=
    wph cC cC ccj cfv cmul co c1 c2 cexp co c1 wph cC cC ccj cfv cmul co cC
      cabs cfv c2 cexp co c1 c2 cexp co wph cC cabs cfv c2 cexp co cC cC ccj
      cfv cmul co wph cC rmmbunit.1 absvalsqd eqcomd wph cC cabs cfv c1 c2
      cexp rmmbunit.2 oveq1d eqtrd c1 c2 cexp co c1 wceq wph sq1 a1i eqtrd $.
  rmmbunrot.1 $e |- ( ph -> X e. CC ) $.
  $( Undo a rotation by its conjugate. $)
  rmmbunrot $p |- ( ph -> ( C x. ( ( * ` C ) x. X ) ) = X ) $=
    wph cC cC ccj cfv cX cmul co cmul co c1 cX cmul co cX wph cC cC ccj cfv cX
      cmul co cmul co cC cC ccj cfv cmul co cX cmul co c1 cX cmul co wph cC cC
      ccj cfv cmul co cX cmul co cC cC ccj cfv cX cmul co cmul co wph cC cC
      ccj cfv cX rmmbunit.1 wph cC rmmbunit.1 cjcld rmmbunrot.1 mulassd eqcomd
      wph cC cC ccj cfv cmul co c1 cX cmul wph cC rmmbunit.1 rmmbunit.2
      rmmbprod oveq1d eqtrd wph cX rmmbunrot.1 mullidd eqtrd $.
$}

${
  rmmbmiss.1 $e |- ( ph -> R e. RR ) $.
  rmmbmiss.2 $e |- ( ph -> 0 < R ) $.
  rmmbmiss.3 $e |- ( ph -> R < 1 ) $.
  rmmbmiss.4 $e |- ( ph -> C e. CC ) $.
  rmmbmiss.5 $e |- ( ph -> ( abs ` C ) = 1 ) $.
  rmmbmiss.6 $e |- ( ph -> W e. CC ) $.
  rmmbmiss.7 $e |- ( ph -> ( abs ` W ) < 1 ) $.
  rmmbmiss.8 $e |- ( ph -> ( ( * ` C ) x. R ) =/= W ) $.
  $( At an input distinct from the omitted point, the radicand is nonzero.
    Here C is the conjugate of the direction of the omitted point. $)
  rmmbmiss $p |- ( ph -> ( ( R - ( C x. W ) ) / ( 1 - ( R x. ( C x. W ) ) ) )
    =/= 0 ) $=
    wph cR cC cW cmul co rmmbmiss.1 wph cc0 cR wph 0red rmmbmiss.1 rmmbmiss.2
      ltled rmmbmiss.3 wph cC cW rmmbmiss.4 rmmbmiss.6 mulcld wph cC cW
      rmmbmiss.4 rmmbmiss.5 rmmbmiss.6 rmmbmiss.7 rmblrtlt wph cR cC cC ccj
      cfv cR cmul co cmul co cC cW cmul co wph cC cC ccj cfv cR cmul co cmul
      co cR wph cC cR rmmbmiss.4 rmmbmiss.5 wph cR rmmbmiss.1 recnd rmmbunrot
      eqcomd wph cC cC ccj cfv cR cmul co cmul co cC cW cmul co wne cC ccj cfv
      cR cmul co cW wne rmmbmiss.8 wph cC cC ccj cfv cR cmul co cmul co cC cW
      cmul co cC ccj cfv cR cmul co cW wph cC ccj cfv cR cmul co cW cC wph cC
      ccj cfv cR wph cC rmmbmiss.4 cjcld wph cR rmmbmiss.1 recnd mulcld
      rmmbmiss.6 rmmbmiss.4 wph cC rmmbmiss.4 rmmbmiss.5 rmmbunit mulcand
      necon3bid mpbird eqnetrd rmmbnz $.
$}

${
  rmmbroot.1 $e |- ( ph -> R e. RR ) $.
  rmmbroot.2 $e |- ( ph -> 0 < R ) $.
  rmmbroot.3 $e |- ( ph -> R < 1 ) $.
  rmmbroot.4 $e |- ( ph -> C e. CC ) $.
  rmmbroot.5 $e |- ( ph -> ( abs ` C ) = 1 ) $.
  rmmbroot.6 $e |- ( ph -> W e. CC ) $.
  rmmbroot.7 $e |- ( ph -> ( abs ` W ) < 1 ) $.
  rmmbroot.8 $e |- ( ph -> Y e. CC ) $.
  rmmbroot.9 $e |- ( ph -> ( Y ^ 2 ) = ( ( R - ( C x. W ) ) / ( 1 - ( R x. ( C
    x. W ) ) ) ) ) $.
  $( The root in the lift is a disk point, for either choice of sign. $)
  rmmbroot $p |- ( ph -> ( abs ` Y ) < 1 ) $=
    wph cR cC cW cmul co cmin co c1 cR cC cW cmul co cmul co cmin co cdiv co
      cY rmmbroot.8 rmmbroot.9 wph cR cC cW cmul co rmmbroot.1 wph cc0 cR wph
      0red rmmbroot.1 rmmbroot.2 ltled rmmbroot.3 wph cC cW rmmbroot.4
      rmmbroot.6 mulcld wph cC cW rmmbroot.4 rmmbroot.5 rmmbroot.6 rmmbroot.7
      rmblrtlt rmmob rmmbsqin $.
  $( The value of the correcting map is complex. $)
  rmmbqcl $p |- ( ph -> ( ( * ` C ) x. ( ( ( sqrt ` R ) - Y ) / ( 1 - ( ( sqrt
    ` R ) x. Y ) ) ) ) e. CC ) $=
    wph cC ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co
      cdiv co wph cC rmmbroot.4 cjcld wph cR csqrt cfv cY wph cR rmmbroot.1
      rmmbroot.2 rmmbroot.3 rmrtsqre wph cc0 cR csqrt cfv wph 0red wph cR
      rmmbroot.1 rmmbroot.2 rmmbroot.3 rmrtsqre wph cR rmmbroot.1 rmmbroot.2
      rmmbroot.3 rmrtsqpos ltled wph cR rmmbroot.1 rmmbroot.2 rmmbroot.3
      rmrtsqlt rmmbroot.8 wph cC cR cW cY rmmbroot.1 rmmbroot.2 rmmbroot.3
      rmmbroot.4 rmmbroot.5 rmmbroot.6 rmmbroot.7 rmmbroot.8 rmmbroot.9
      rmmbroot rmmbcl mulcld $.
  $( The correcting map takes values in the open unit disk. $)
  rmmbqlt $p |- ( ph -> ( abs ` ( ( * ` C ) x. ( ( ( sqrt ` R ) - Y ) / ( 1 -
    ( ( sqrt ` R ) x. Y ) ) ) ) ) < 1 ) $=
    wph cC ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co
      cdiv co wph cC rmmbroot.4 cjcld wph cC ccj cfv cabs cfv cC cabs cfv c1
      wph cC rmmbroot.4 abscjd rmmbroot.5 eqtrd wph cR csqrt cfv cY wph cR
      rmmbroot.1 rmmbroot.2 rmmbroot.3 rmrtsqre wph cc0 cR csqrt cfv wph 0red
      wph cR rmmbroot.1 rmmbroot.2 rmmbroot.3 rmrtsqre wph cR rmmbroot.1
      rmmbroot.2 rmmbroot.3 rmrtsqpos ltled wph cR rmmbroot.1 rmmbroot.2
      rmmbroot.3 rmrtsqlt rmmbroot.8 wph cC cR cW cY rmmbroot.1 rmmbroot.2
      rmmbroot.3 rmmbroot.4 rmmbroot.5 rmmbroot.6 rmmbroot.7 rmmbroot.8
      rmmbroot.9 rmmbroot rmmbcl wph cR csqrt cfv cY wph cR rmmbroot.1
      rmmbroot.2 rmmbroot.3 rmrtsqre wph cc0 cR csqrt cfv wph 0red wph cR
      rmmbroot.1 rmmbroot.2 rmmbroot.3 rmrtsqre wph cR rmmbroot.1 rmmbroot.2
      rmmbroot.3 rmrtsqpos ltled wph cR rmmbroot.1 rmmbroot.2 rmmbroot.3
      rmrtsqlt rmmbroot.8 wph cC cR cW cY rmmbroot.1 rmmbroot.2 rmmbroot.3
      rmmbroot.4 rmmbroot.5 rmmbroot.6 rmmbroot.7 rmmbroot.8 rmmbroot.9
      rmmbroot rmmob rmblrtlt $.
  $( Rotating the lifted point and applying the inner involution recovers the
    chosen square root. $)
  rmmbstrip $p |- ( ph -> ( ( ( sqrt ` R ) - ( C x. ( ( * ` C ) x. ( ( ( sqrt
    ` R ) - Y ) / ( 1 - ( ( sqrt ` R ) x. Y ) ) ) ) ) ) / ( 1 - ( ( sqrt ` R )
    x. ( C x. ( ( * ` C ) x. ( ( ( sqrt ` R ) - Y ) / ( 1 - ( ( sqrt ` R ) x.
    Y ) ) ) ) ) ) ) ) = Y ) $=
    wph cR csqrt cfv cC cC ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY
      cmul co cmin co cdiv co cmul co cmul co cmin co c1 cR csqrt cfv cC cC
      ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv
      co cmul co cmul co cmul co cmin co cdiv co cR csqrt cfv cR csqrt cfv cY
      cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmin co c1 cR csqrt
      cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co
      cmul co cmin co cdiv co cY wph cR csqrt cfv cC cC ccj cfv cR csqrt cfv
      cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co cmul co
      cmin co cR csqrt cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co
      cmin co cdiv co cmin co c1 cR csqrt cfv cC cC ccj cfv cR csqrt cfv cY
      cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co cmul co cmul
      co cmin co c1 cR csqrt cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY
      cmul co cmin co cdiv co cmul co cmin co cdiv wph cC cC ccj cfv cR csqrt
      cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co cmul
      co cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cR
      csqrt cfv cmin wph cC cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co
      cmin co cdiv co rmmbroot.4 rmmbroot.5 wph cR csqrt cfv cY wph cR
      rmmbroot.1 rmmbroot.2 rmmbroot.3 rmrtsqre wph cc0 cR csqrt cfv wph 0red
      wph cR rmmbroot.1 rmmbroot.2 rmmbroot.3 rmrtsqre wph cR rmmbroot.1
      rmmbroot.2 rmmbroot.3 rmrtsqpos ltled wph cR rmmbroot.1 rmmbroot.2
      rmmbroot.3 rmrtsqlt rmmbroot.8 wph cC cR cW cY rmmbroot.1 rmmbroot.2
      rmmbroot.3 rmmbroot.4 rmmbroot.5 rmmbroot.6 rmmbroot.7 rmmbroot.8
      rmmbroot.9 rmmbroot rmmbcl rmmbunrot oveq2d wph cR csqrt cfv cC cC ccj
      cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co
      cmul co cmul co cmul co cR csqrt cfv cR csqrt cfv cY cmin co c1 cR csqrt
      cfv cY cmul co cmin co cdiv co cmul co c1 cmin wph cC cC ccj cfv cR
      csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co
      cmul co cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv
      co cR csqrt cfv cmul wph cC cR csqrt cfv cY cmin co c1 cR csqrt cfv cY
      cmul co cmin co cdiv co rmmbroot.4 rmmbroot.5 wph cR csqrt cfv cY wph cR
      rmmbroot.1 rmmbroot.2 rmmbroot.3 rmrtsqre wph cc0 cR csqrt cfv wph 0red
      wph cR rmmbroot.1 rmmbroot.2 rmmbroot.3 rmrtsqre wph cR rmmbroot.1
      rmmbroot.2 rmmbroot.3 rmrtsqpos ltled wph cR rmmbroot.1 rmmbroot.2
      rmmbroot.3 rmrtsqlt rmmbroot.8 wph cC cR cW cY rmmbroot.1 rmmbroot.2
      rmmbroot.3 rmmbroot.4 rmmbroot.5 rmmbroot.6 rmmbroot.7 rmmbroot.8
      rmmbroot.9 rmmbroot rmmbcl rmmbunrot oveq2d oveq2d oveq12d wph cR csqrt
      cfv cY wph cR rmmbroot.1 rmmbroot.2 rmmbroot.3 rmrtsqre wph cc0 cR csqrt
      cfv wph 0red wph cR rmmbroot.1 rmmbroot.2 rmmbroot.3 rmrtsqre wph cR
      rmmbroot.1 rmmbroot.2 rmmbroot.3 rmrtsqpos ltled wph cR rmmbroot.1
      rmmbroot.2 rmmbroot.3 rmrtsqlt rmmbroot.8 wph cC cR cW cY rmmbroot.1
      rmmbroot.2 rmmbroot.3 rmmbroot.4 rmmbroot.5 rmmbroot.6 rmmbroot.7
      rmmbroot.8 rmmbroot.9 rmmbroot rmmbinv eqtrd $.
  $( Right inverse identity for any chosen value of the square root. In
    particular this applies pointwise to a holomorphic choice, if one has been
    made. $)
  rmmbri $p |- ( ph -> ( ( ( * ` C ) x. ( ( ( sqrt ` R ) - Y ) / ( 1 - ( (
    sqrt ` R ) x. Y ) ) ) ) x. ( ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) - ( C
    x. ( ( * ` C ) x. ( ( ( sqrt ` R ) - Y ) / ( 1 - ( ( sqrt ` R ) x. Y ) ) )
    ) ) ) / ( 1 - ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) x. ( C x. ( ( * ` C
    ) x. ( ( ( sqrt ` R ) - Y ) / ( 1 - ( ( sqrt ` R ) x. Y ) ) ) ) ) ) ) ) )
    = W ) $=
    wph cC cC ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin
      co cdiv co cmul co c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cC
      ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv
      co cmul co cmul co cmin co c1 c2 cR csqrt cfv cmul co c1 cR caddc co
      cdiv co cC cC ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co
      cmin co cdiv co cmul co cmul co cmul co cmin co cdiv co cmul co cmul co
      cC cW cmul co wceq cC ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY
      cmul co cmin co cdiv co cmul co c2 cR csqrt cfv cmul co c1 cR caddc co
      cdiv co cC cC ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co
      cmin co cdiv co cmul co cmul co cmin co c1 c2 cR csqrt cfv cmul co c1 cR
      caddc co cdiv co cC cC ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv
      cY cmul co cmin co cdiv co cmul co cmul co cmul co cmin co cdiv co cmul
      co cW wceq wph cC cC ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY
      cmul co cmin co cdiv co cmul co c2 cR csqrt cfv cmul co c1 cR caddc co
      cdiv co cC cC ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co
      cmin co cdiv co cmul co cmul co cmin co c1 c2 cR csqrt cfv cmul co c1 cR
      caddc co cdiv co cC cC ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv
      cY cmul co cmin co cdiv co cmul co cmul co cmul co cmin co cdiv co cmul
      co cmul co cR cR cC cW cmul co cmin co c1 cR cC cW cmul co cmul co cmin
      co cdiv co cmin co c1 cR cR cC cW cmul co cmin co c1 cR cC cW cmul co
      cmul co cmin co cdiv co cmul co cmin co cdiv co cC cW cmul co wph cC cC
      ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv
      co cmul co c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cC ccj cfv
      cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul
      co cmul co cmin co c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC
      cC ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co
      cdiv co cmul co cmul co cmul co cmin co cdiv co cmul co cmul co cR cR
      csqrt cfv cC cC ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul
      co cmin co cdiv co cmul co cmul co cmin co c1 cR csqrt cfv cC cC ccj cfv
      cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul
      co cmul co cmul co cmin co cdiv co c2 cexp co cmin co c1 cR cR csqrt cfv
      cC cC ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co
      cdiv co cmul co cmul co cmin co c1 cR csqrt cfv cC cC ccj cfv cR csqrt
      cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co cmul
      co cmul co cmin co cdiv co c2 cexp co cmul co cmin co cdiv co cR cR cC
      cW cmul co cmin co c1 cR cC cW cmul co cmul co cmin co cdiv co cmin co
      c1 cR cR cC cW cmul co cmin co c1 cR cC cW cmul co cmul co cmin co cdiv
      co cmul co cmin co cdiv co wph cC cR cC ccj cfv cR csqrt cfv cY cmin co
      c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co rmmbroot.1 rmmbroot.2
      rmmbroot.3 rmmbroot.4 rmmbroot.5 wph cC cR cW cY rmmbroot.1 rmmbroot.2
      rmmbroot.3 rmmbroot.4 rmmbroot.5 rmmbroot.6 rmmbroot.7 rmmbroot.8
      rmmbroot.9 rmmbqcl wph cC cR cW cY rmmbroot.1 rmmbroot.2 rmmbroot.3
      rmmbroot.4 rmmbroot.5 rmmbroot.6 rmmbroot.7 rmmbroot.8 rmmbroot.9
      rmmbqlt rmblfac wph cR cR csqrt cfv cC cC ccj cfv cR csqrt cfv cY cmin
      co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co cmul co cmin co c1
      cR csqrt cfv cC cC ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY
      cmul co cmin co cdiv co cmul co cmul co cmul co cmin co cdiv co c2 cexp
      co cmin co cR cR cC cW cmul co cmin co c1 cR cC cW cmul co cmul co cmin
      co cdiv co cmin co c1 cR cR csqrt cfv cC cC ccj cfv cR csqrt cfv cY cmin
      co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co cmul co cmin co c1
      cR csqrt cfv cC cC ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY
      cmul co cmin co cdiv co cmul co cmul co cmul co cmin co cdiv co c2 cexp
      co cmul co cmin co c1 cR cR cC cW cmul co cmin co c1 cR cC cW cmul co
      cmul co cmin co cdiv co cmul co cmin co cdiv wph cR csqrt cfv cC cC ccj
      cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co
      cmul co cmul co cmin co c1 cR csqrt cfv cC cC ccj cfv cR csqrt cfv cY
      cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co cmul co cmul
      co cmin co cdiv co c2 cexp co cR cC cW cmul co cmin co c1 cR cC cW cmul
      co cmul co cmin co cdiv co cR cmin wph cR csqrt cfv cC cC ccj cfv cR
      csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co
      cmul co cmin co c1 cR csqrt cfv cC cC ccj cfv cR csqrt cfv cY cmin co c1
      cR csqrt cfv cY cmul co cmin co cdiv co cmul co cmul co cmul co cmin co
      cdiv co c2 cexp co cY c2 cexp co cR cC cW cmul co cmin co c1 cR cC cW
      cmul co cmul co cmin co cdiv co wph cR csqrt cfv cC cC ccj cfv cR csqrt
      cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co cmul
      co cmin co c1 cR csqrt cfv cC cC ccj cfv cR csqrt cfv cY cmin co c1 cR
      csqrt cfv cY cmul co cmin co cdiv co cmul co cmul co cmul co cmin co
      cdiv co cY c2 cexp wph cC cR cW cY rmmbroot.1 rmmbroot.2 rmmbroot.3
      rmmbroot.4 rmmbroot.5 rmmbroot.6 rmmbroot.7 rmmbroot.8 rmmbroot.9
      rmmbstrip oveq1d rmmbroot.9 eqtrd oveq2d wph cR cR csqrt cfv cC cC ccj
      cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co
      cmul co cmul co cmin co c1 cR csqrt cfv cC cC ccj cfv cR csqrt cfv cY
      cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co cmul co cmul
      co cmin co cdiv co c2 cexp co cmul co cR cR cC cW cmul co cmin co c1 cR
      cC cW cmul co cmul co cmin co cdiv co cmul co c1 cmin wph cR csqrt cfv
      cC cC ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co
      cdiv co cmul co cmul co cmin co c1 cR csqrt cfv cC cC ccj cfv cR csqrt
      cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co cmul
      co cmul co cmin co cdiv co c2 cexp co cR cC cW cmul co cmin co c1 cR cC
      cW cmul co cmul co cmin co cdiv co cR cmul wph cR csqrt cfv cC cC ccj
      cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co
      cmul co cmul co cmin co c1 cR csqrt cfv cC cC ccj cfv cR csqrt cfv cY
      cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co cmul co cmul
      co cmin co cdiv co c2 cexp co cY c2 cexp co cR cC cW cmul co cmin co c1
      cR cC cW cmul co cmul co cmin co cdiv co wph cR csqrt cfv cC cC ccj cfv
      cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul
      co cmul co cmin co c1 cR csqrt cfv cC cC ccj cfv cR csqrt cfv cY cmin co
      c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co cmul co cmul co cmin
      co cdiv co cY c2 cexp wph cC cR cW cY rmmbroot.1 rmmbroot.2 rmmbroot.3
      rmmbroot.4 rmmbroot.5 rmmbroot.6 rmmbroot.7 rmmbroot.8 rmmbroot.9
      rmmbstrip oveq1d rmmbroot.9 eqtrd oveq2d oveq2d oveq12d eqtrd wph cR cC
      cW cmul co rmmbroot.1 wph cc0 cR wph 0red rmmbroot.1 rmmbroot.2 ltled
      rmmbroot.3 wph cC cW rmmbroot.4 rmmbroot.6 mulcld wph cC cW rmmbroot.4
      rmmbroot.5 rmmbroot.6 rmmbroot.7 rmblrtlt rmmbinv eqtrd wph cC ccj cfv
      cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul
      co c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR csqrt
      cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co cmul
      co cmin co c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cC ccj
      cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co
      cmul co cmul co cmul co cmin co cdiv co cmul co cW cC wph cC c2 cR csqrt
      cfv cmul co c1 cR caddc co cdiv co cC ccj cfv cR csqrt cfv cY cmin co c1
      cR csqrt cfv cY cmul co cmin co cdiv co cmul co wph cR rmmbroot.1
      rmmbroot.2 rmmbroot.3 rmrtre wph cc0 c2 cR csqrt cfv cmul co c1 cR caddc
      co cdiv co wph 0red wph cR rmmbroot.1 rmmbroot.2 rmmbroot.3 rmrtre wph
      cR rmmbroot.1 rmmbroot.2 rmmbroot.3 rmrtpos ltled wph cR rmmbroot.1
      rmmbroot.2 rmmbroot.3 rmrate rmmbroot.4 rmmbroot.5 wph cC cR cW cY
      rmmbroot.1 rmmbroot.2 rmmbroot.3 rmmbroot.4 rmmbroot.5 rmmbroot.6
      rmmbroot.7 rmmbroot.8 rmmbroot.9 rmmbqcl wph cC cR cW cY rmmbroot.1
      rmmbroot.2 rmmbroot.3 rmmbroot.4 rmmbroot.5 rmmbroot.6 rmmbroot.7
      rmmbroot.8 rmmbroot.9 rmmbqlt rmblcl rmmbroot.6 rmmbroot.4 wph cC
      rmmbroot.4 rmmbroot.5 rmmbunit mulcand mpbid $.
${
  rmmbgain.1 $e |- ( ph -> W =/= 0 ) $.
  $( A lifted nonzero input increases strictly in absolute value. $)
  rmmbgain $p |- ( ph -> ( abs ` W ) < ( abs ` ( ( * ` C ) x. ( ( ( sqrt ` R )
    - Y ) / ( 1 - ( ( sqrt ` R ) x. Y ) ) ) ) ) ) $=
    wph cW cabs cfv cC ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul
      co cmin co cdiv co cmul co c2 cR csqrt cfv cmul co c1 cR caddc co cdiv
      co cC cC ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin
      co cdiv co cmul co cmul co cmin co c1 c2 cR csqrt cfv cmul co c1 cR
      caddc co cdiv co cC cC ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv
      cY cmul co cmin co cdiv co cmul co cmul co cmul co cmin co cdiv co cmul
      co cabs cfv cC ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul
      co cmin co cdiv co cmul co cabs cfv clt wph cW cC ccj cfv cR csqrt cfv
      cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co c2 cR
      csqrt cfv cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR csqrt cfv cY
      cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co cmul co cmin
      co c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR
      csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co
      cmul co cmul co cmin co cdiv co cmul co cabs wph cC ccj cfv cR csqrt cfv
      cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co c2 cR
      csqrt cfv cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR csqrt cfv cY
      cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co cmul co cmin
      co c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR
      csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co
      cmul co cmul co cmin co cdiv co cmul co cW wph cC cR cW cY rmmbroot.1
      rmmbroot.2 rmmbroot.3 rmmbroot.4 rmmbroot.5 rmmbroot.6 rmmbroot.7
      rmmbroot.8 rmmbroot.9 rmmbri eqcomd fveq2d wph cC c2 cR csqrt cfv cmul
      co c1 cR caddc co cdiv co cC ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt
      cfv cY cmul co cmin co cdiv co cmul co wph cR rmmbroot.1 rmmbroot.2
      rmmbroot.3 rmrtre wph cc0 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co
      wph 0red wph cR rmmbroot.1 rmmbroot.2 rmmbroot.3 rmrtre wph cR
      rmmbroot.1 rmmbroot.2 rmmbroot.3 rmrtpos ltled wph cR rmmbroot.1
      rmmbroot.2 rmmbroot.3 rmrate rmmbroot.4 rmmbroot.5 wph cC cR cW cY
      rmmbroot.1 rmmbroot.2 rmmbroot.3 rmmbroot.4 rmmbroot.5 rmmbroot.6
      rmmbroot.7 rmmbroot.8 rmmbroot.9 rmmbqcl wph cC cR cW cY rmmbroot.1
      rmmbroot.2 rmmbroot.3 rmmbroot.4 rmmbroot.5 rmmbroot.6 rmmbroot.7
      rmmbroot.8 rmmbroot.9 rmmbqlt wph cC ccj cfv cR csqrt cfv cY cmin co c1
      cR csqrt cfv cY cmul co cmin co cdiv co cmul co c2 cR csqrt cfv cmul co
      c1 cR caddc co cdiv co cC cC ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt
      cfv cY cmul co cmin co cdiv co cmul co cmul co cmin co c1 c2 cR csqrt
      cfv cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR csqrt cfv cY cmin co
      c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co cmul co cmul co cmin
      co cdiv co wph cC cR cW cY rmmbroot.1 rmmbroot.2 rmmbroot.3 rmmbroot.4
      rmmbroot.5 rmmbroot.6 rmmbroot.7 rmmbroot.8 rmmbroot.9 rmmbqcl wph cC c2
      cR csqrt cfv cmul co c1 cR caddc co cdiv co cC ccj cfv cR csqrt cfv cY
      cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co wph cR
      rmmbroot.1 rmmbroot.2 rmmbroot.3 rmrtre wph cc0 c2 cR csqrt cfv cmul co
      c1 cR caddc co cdiv co wph 0red wph cR rmmbroot.1 rmmbroot.2 rmmbroot.3
      rmrtre wph cR rmmbroot.1 rmmbroot.2 rmmbroot.3 rmrtpos ltled wph cR
      rmmbroot.1 rmmbroot.2 rmmbroot.3 rmrate rmmbroot.4 rmmbroot.5 wph cC cR
      cW cY rmmbroot.1 rmmbroot.2 rmmbroot.3 rmmbroot.4 rmmbroot.5 rmmbroot.6
      rmmbroot.7 rmmbroot.8 rmmbroot.9 rmmbqcl wph cC cR cW cY rmmbroot.1
      rmmbroot.2 rmmbroot.3 rmmbroot.4 rmmbroot.5 rmmbroot.6 rmmbroot.7
      rmmbroot.8 rmmbroot.9 rmmbqlt rmblmcl wph cC ccj cfv cR csqrt cfv cY
      cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co c2 cR csqrt
      cfv cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR csqrt cfv cY cmin co
      c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co cmul co cmin co c1 c2
      cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR csqrt cfv
      cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co cmul co
      cmul co cmin co cdiv co cmul co cW cc0 wph cC cR cW cY rmmbroot.1
      rmmbroot.2 rmmbroot.3 rmmbroot.4 rmmbroot.5 rmmbroot.6 rmmbroot.7
      rmmbroot.8 rmmbroot.9 rmmbri rmmbgain.1 eqnetrd mulne0bad rmblstr
      eqbrtrd $.
$}

${
  rmmbqinj.1 $e |- ( ph -> V e. CC ) $.
  rmmbqinj.2 $e |- ( ph -> ( abs ` V ) < 1 ) $.
  rmmbqinj.3 $e |- ( ph -> X e. CC ) $.
  rmmbqinj.4 $e |- ( ph -> ( X ^ 2 ) = ( ( R - ( C x. V ) ) / ( 1 - ( R x. ( C
    x. V ) ) ) ) ) $.
  rmmbqinj.5 $e |- ( ph -> ( ( * ` C ) x. ( ( ( sqrt ` R ) - Y ) / ( 1 - ( (
    sqrt ` R ) x. Y ) ) ) ) = ( ( * ` C ) x. ( ( ( sqrt ` R ) - X ) / ( 1 - (
    ( sqrt ` R ) x. X ) ) ) ) ) $.
  $( Equal lifted points have equal inputs. Thus every single-valued choice of
    the roots produces an injection. $)
  rmmbqinj $p |- ( ph -> W = V ) $=
    wph cW cC ccj cfv cR csqrt cfv cX cmin co c1 cR csqrt cfv cX cmul co cmin
      co cdiv co cmul co c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cC
      ccj cfv cR csqrt cfv cX cmin co c1 cR csqrt cfv cX cmul co cmin co cdiv
      co cmul co cmul co cmin co c1 c2 cR csqrt cfv cmul co c1 cR caddc co
      cdiv co cC cC ccj cfv cR csqrt cfv cX cmin co c1 cR csqrt cfv cX cmul co
      cmin co cdiv co cmul co cmul co cmul co cmin co cdiv co cmul co cV wph
      cW cC ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co
      cdiv co cmul co c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cC ccj
      cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co
      cmul co cmul co cmin co c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv
      co cC cC ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin
      co cdiv co cmul co cmul co cmul co cmin co cdiv co cmul co cC ccj cfv cR
      csqrt cfv cX cmin co c1 cR csqrt cfv cX cmul co cmin co cdiv co cmul co
      c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR csqrt
      cfv cX cmin co c1 cR csqrt cfv cX cmul co cmin co cdiv co cmul co cmul
      co cmin co c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cC ccj
      cfv cR csqrt cfv cX cmin co c1 cR csqrt cfv cX cmul co cmin co cdiv co
      cmul co cmul co cmul co cmin co cdiv co cmul co wph cC ccj cfv cR csqrt
      cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co c2 cR
      csqrt cfv cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR csqrt cfv cY
      cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co cmul co cmin
      co c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR
      csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co
      cmul co cmul co cmin co cdiv co cmul co cW wph cC cR cW cY rmmbroot.1
      rmmbroot.2 rmmbroot.3 rmmbroot.4 rmmbroot.5 rmmbroot.6 rmmbroot.7
      rmmbroot.8 rmmbroot.9 rmmbri eqcomd wph cC ccj cfv cR csqrt cfv cY cmin
      co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co cC ccj cfv cR
      csqrt cfv cX cmin co c1 cR csqrt cfv cX cmul co cmin co cdiv co cmul co
      c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR csqrt
      cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co cmul
      co cmin co c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC cC ccj
      cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co
      cmul co cmul co cmul co cmin co cdiv co c2 cR csqrt cfv cmul co c1 cR
      caddc co cdiv co cC cC ccj cfv cR csqrt cfv cX cmin co c1 cR csqrt cfv
      cX cmul co cmin co cdiv co cmul co cmul co cmin co c1 c2 cR csqrt cfv
      cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR csqrt cfv cX cmin co c1
      cR csqrt cfv cX cmul co cmin co cdiv co cmul co cmul co cmul co cmin co
      cdiv co cmul rmmbqinj.5 wph c2 cR csqrt cfv cmul co c1 cR caddc co cdiv
      co cC cC ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin
      co cdiv co cmul co cmul co cmin co c2 cR csqrt cfv cmul co c1 cR caddc
      co cdiv co cC cC ccj cfv cR csqrt cfv cX cmin co c1 cR csqrt cfv cX cmul
      co cmin co cdiv co cmul co cmul co cmin co c1 c2 cR csqrt cfv cmul co c1
      cR caddc co cdiv co cC cC ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt
      cfv cY cmul co cmin co cdiv co cmul co cmul co cmul co cmin co c1 c2 cR
      csqrt cfv cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR csqrt cfv cX
      cmin co c1 cR csqrt cfv cX cmul co cmin co cdiv co cmul co cmul co cmul
      co cmin co cdiv wph cC cC ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt
      cfv cY cmul co cmin co cdiv co cmul co cmul co cC cC ccj cfv cR csqrt
      cfv cX cmin co c1 cR csqrt cfv cX cmul co cmin co cdiv co cmul co cmul
      co c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cmin wph cC ccj cfv cR
      csqrt cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co
      cC ccj cfv cR csqrt cfv cX cmin co c1 cR csqrt cfv cX cmul co cmin co
      cdiv co cmul co cC cmul rmmbqinj.5 oveq2d oveq2d wph c2 cR csqrt cfv
      cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR csqrt cfv cY cmin co c1
      cR csqrt cfv cY cmul co cmin co cdiv co cmul co cmul co cmul co c2 cR
      csqrt cfv cmul co c1 cR caddc co cdiv co cC cC ccj cfv cR csqrt cfv cX
      cmin co c1 cR csqrt cfv cX cmul co cmin co cdiv co cmul co cmul co cmul
      co c1 cmin wph cC cC ccj cfv cR csqrt cfv cY cmin co c1 cR csqrt cfv cY
      cmul co cmin co cdiv co cmul co cmul co cC cC ccj cfv cR csqrt cfv cX
      cmin co c1 cR csqrt cfv cX cmul co cmin co cdiv co cmul co cmul co c2 cR
      csqrt cfv cmul co c1 cR caddc co cdiv co cmul wph cC ccj cfv cR csqrt
      cfv cY cmin co c1 cR csqrt cfv cY cmul co cmin co cdiv co cmul co cC ccj
      cfv cR csqrt cfv cX cmin co c1 cR csqrt cfv cX cmul co cmin co cdiv co
      cmul co cC cmul rmmbqinj.5 oveq2d oveq2d oveq2d oveq12d oveq12d eqtrd
      wph cC cR cV cX rmmbroot.1 rmmbroot.2 rmmbroot.3 rmmbroot.4 rmmbroot.5
      rmmbqinj.1 rmmbqinj.2 rmmbqinj.3 rmmbqinj.4 rmmbri eqtrd $.
$}

$}

${
  rmmbq0.1 $e |- ( ph -> R e. RR ) $.
  rmmbq0.2 $e |- ( ph -> 0 < R ) $.
  rmmbq0.3 $e |- ( ph -> R < 1 ) $.
  rmmbq0.4 $e |- ( ph -> C e. CC ) $.
  rmmbq0.5 $e |- ( ph -> ( abs ` C ) = 1 ) $.
  $( At zero the choice of the positive root of R yields zero after lifting.
    $)
  rmmbq0 $p |- ( ph -> ( ( * ` C ) x. ( ( ( sqrt ` R ) - ( sqrt ` R ) ) / ( 1
    - ( ( sqrt ` R ) x. ( sqrt ` R ) ) ) ) ) = 0 ) $=
    wph cC ccj cfv cR csqrt cfv cR csqrt cfv cmin co c1 cR csqrt cfv cR csqrt
      cfv cmul co cmin co cdiv co cmul co cC ccj cfv cc0 cmul co cc0 wph cR
      csqrt cfv cR csqrt cfv cmin co c1 cR csqrt cfv cR csqrt cfv cmul co cmin
      co cdiv co cc0 cC ccj cfv cmul wph cR csqrt cfv wph cR rmmbq0.1 rmmbq0.2
      rmmbq0.3 rmrtsqre wph cc0 cR csqrt cfv wph 0red wph cR rmmbq0.1 rmmbq0.2
      rmmbq0.3 rmrtsqre wph cR rmmbq0.1 rmmbq0.2 rmmbq0.3 rmrtsqpos ltled wph
      cR rmmbq0.1 rmmbq0.2 rmmbq0.3 rmrtsqlt rmmbt oveq2d wph cC ccj cfv wph
      cC rmmbq0.4 cjcld mul01d eqtrd $.
  $( The principal square root makes the required choice at the origin. $)
  rmmbqs0 $p |- ( ph -> ( ( * ` C ) x. ( ( ( sqrt ` R ) - ( sqrt ` ( ( R - ( C
    x. 0 ) ) / ( 1 - ( R x. ( C x. 0 ) ) ) ) ) ) / ( 1 - ( ( sqrt ` R ) x. (
    sqrt ` ( ( R - ( C x. 0 ) ) / ( 1 - ( R x. ( C x. 0 ) ) ) ) ) ) ) ) ) = 0
    ) $=
    wph cC ccj cfv cR csqrt cfv cR cC cc0 cmul co cmin co c1 cR cC cc0 cmul co
      cmul co cmin co cdiv co csqrt cfv cmin co c1 cR csqrt cfv cR cC cc0 cmul
      co cmin co c1 cR cC cc0 cmul co cmul co cmin co cdiv co csqrt cfv cmul
      co cmin co cdiv co cmul co cC ccj cfv cR csqrt cfv cR csqrt cfv cmin co
      c1 cR csqrt cfv cR csqrt cfv cmul co cmin co cdiv co cmul co cc0 wph cR
      csqrt cfv cR cC cc0 cmul co cmin co c1 cR cC cc0 cmul co cmul co cmin co
      cdiv co csqrt cfv cmin co c1 cR csqrt cfv cR cC cc0 cmul co cmin co c1
      cR cC cc0 cmul co cmul co cmin co cdiv co csqrt cfv cmul co cmin co cdiv
      co cR csqrt cfv cR csqrt cfv cmin co c1 cR csqrt cfv cR csqrt cfv cmul
      co cmin co cdiv co cC ccj cfv cmul wph cR csqrt cfv cR cC cc0 cmul co
      cmin co c1 cR cC cc0 cmul co cmul co cmin co cdiv co csqrt cfv cmin co
      cR csqrt cfv cR csqrt cfv cmin co c1 cR csqrt cfv cR cC cc0 cmul co cmin
      co c1 cR cC cc0 cmul co cmul co cmin co cdiv co csqrt cfv cmul co cmin
      co c1 cR csqrt cfv cR csqrt cfv cmul co cmin co cdiv wph cR cC cc0 cmul
      co cmin co c1 cR cC cc0 cmul co cmul co cmin co cdiv co csqrt cfv cR
      csqrt cfv cR csqrt cfv cmin wph cR cC cc0 cmul co cmin co c1 cR cC cc0
      cmul co cmul co cmin co cdiv co cR csqrt wph cR cC cc0 cmul co cmin co
      c1 cR cC cc0 cmul co cmul co cmin co cdiv co cR cc0 cmin co c1 cR cc0
      cmul co cmin co cdiv co cR wph cR cC cc0 cmul co cmin co cR cc0 cmin co
      c1 cR cC cc0 cmul co cmul co cmin co c1 cR cc0 cmul co cmin co cdiv wph
      cC cc0 cmul co cc0 cR cmin wph cC rmmbq0.4 mul01d oveq2d wph cR cC cc0
      cmul co cmul co cR cc0 cmul co c1 cmin wph cC cc0 cmul co cc0 cR cmul
      wph cC rmmbq0.4 mul01d oveq2d oveq2d oveq12d wph cR rmmbq0.1 rmmb0 eqtrd
      fveq2d oveq2d wph cR csqrt cfv cR cC cc0 cmul co cmin co c1 cR cC cc0
      cmul co cmul co cmin co cdiv co csqrt cfv cmul co cR csqrt cfv cR csqrt
      cfv cmul co c1 cmin wph cR cC cc0 cmul co cmin co c1 cR cC cc0 cmul co
      cmul co cmin co cdiv co csqrt cfv cR csqrt cfv cR csqrt cfv cmul wph cR
      cC cc0 cmul co cmin co c1 cR cC cc0 cmul co cmul co cmin co cdiv co cR
      csqrt wph cR cC cc0 cmul co cmin co c1 cR cC cc0 cmul co cmul co cmin co
      cdiv co cR cc0 cmin co c1 cR cc0 cmul co cmin co cdiv co cR wph cR cC
      cc0 cmul co cmin co cR cc0 cmin co c1 cR cC cc0 cmul co cmul co cmin co
      c1 cR cc0 cmul co cmin co cdiv wph cC cc0 cmul co cc0 cR cmin wph cC
      rmmbq0.4 mul01d oveq2d wph cR cC cc0 cmul co cmul co cR cc0 cmul co c1
      cmin wph cC cc0 cmul co cc0 cR cmul wph cC rmmbq0.4 mul01d oveq2d oveq2d
      oveq12d wph cR rmmbq0.1 rmmb0 eqtrd fveq2d oveq2d oveq2d oveq12d oveq2d
      wph cC cR rmmbq0.1 rmmbq0.2 rmmbq0.3 rmmbq0.4 rmmbq0.5 rmmbq0 eqtrd $.
  rmmbqs.1 $e |- ( ph -> W e. CC ) $.
  rmmbqs.2 $e |- ( ph -> ( abs ` W ) < 1 ) $.
  $( A concrete pointwise selection inside the disk. This claim makes no
    assertion of continuity. $)
  rmmbqslt $p |- ( ph -> ( abs ` ( ( * ` C ) x. ( ( ( sqrt ` R ) - ( sqrt ` (
    ( R - ( C x. W ) ) / ( 1 - ( R x. ( C x. W ) ) ) ) ) ) / ( 1 - ( ( sqrt `
    R ) x. ( sqrt ` ( ( R - ( C x. W ) ) / ( 1 - ( R x. ( C x. W ) ) ) ) ) ) )
    ) ) ) < 1 ) $=
    wph cC cR cW cR cC cW cmul co cmin co c1 cR cC cW cmul co cmul co cmin co
      cdiv co csqrt cfv rmmbq0.1 rmmbq0.2 rmmbq0.3 rmmbq0.4 rmmbq0.5 rmmbqs.1
      rmmbqs.2 wph cR cC cW cmul co cmin co c1 cR cC cW cmul co cmul co cmin
      co cdiv co wph cR cC cW cmul co rmmbq0.1 wph cc0 cR wph 0red rmmbq0.1
      rmmbq0.2 ltled rmmbq0.3 wph cC cW rmmbq0.4 rmmbqs.1 mulcld wph cC cW
      rmmbq0.4 rmmbq0.5 rmmbqs.1 rmmbqs.2 rmblrtlt rmmbcl sqrtcld wph cR cC cW
      cmul co cmin co c1 cR cC cW cmul co cmul co cmin co cdiv co wph cR cC cW
      cmul co rmmbq0.1 wph cc0 cR wph 0red rmmbq0.1 rmmbq0.2 ltled rmmbq0.3
      wph cC cW rmmbq0.4 rmmbqs.1 mulcld wph cC cW rmmbq0.4 rmmbq0.5 rmmbqs.1
      rmmbqs.2 rmblrtlt rmmbcl sqsqrtd rmmbqlt $.
  $( An explicit pointwise right inverse via the principal square root,
    independent of the existence of a holomorphic branch. $)
  rmmbqs $p |- ( ph -> ( ( ( * ` C ) x. ( ( ( sqrt ` R ) - ( sqrt ` ( ( R - (
    C x. W ) ) / ( 1 - ( R x. ( C x. W ) ) ) ) ) ) / ( 1 - ( ( sqrt ` R ) x. (
    sqrt ` ( ( R - ( C x. W ) ) / ( 1 - ( R x. ( C x. W ) ) ) ) ) ) ) ) ) x. (
    ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) - ( C x. ( ( * ` C ) x. ( ( ( sqrt
    ` R ) - ( sqrt ` ( ( R - ( C x. W ) ) / ( 1 - ( R x. ( C x. W ) ) ) ) ) )
    / ( 1 - ( ( sqrt ` R ) x. ( sqrt ` ( ( R - ( C x. W ) ) / ( 1 - ( R x. ( C
    x. W ) ) ) ) ) ) ) ) ) ) ) / ( 1 - ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) )
    x. ( C x. ( ( * ` C ) x. ( ( ( sqrt ` R ) - ( sqrt ` ( ( R - ( C x. W ) )
    / ( 1 - ( R x. ( C x. W ) ) ) ) ) ) / ( 1 - ( ( sqrt ` R ) x. ( sqrt ` ( (
    R - ( C x. W ) ) / ( 1 - ( R x. ( C x. W ) ) ) ) ) ) ) ) ) ) ) ) ) ) = W )
    $=
    wph cC cR cW cR cC cW cmul co cmin co c1 cR cC cW cmul co cmul co cmin co
      cdiv co csqrt cfv rmmbq0.1 rmmbq0.2 rmmbq0.3 rmmbq0.4 rmmbq0.5 rmmbqs.1
      rmmbqs.2 wph cR cC cW cmul co cmin co c1 cR cC cW cmul co cmul co cmin
      co cdiv co wph cR cC cW cmul co rmmbq0.1 wph cc0 cR wph 0red rmmbq0.1
      rmmbq0.2 ltled rmmbq0.3 wph cC cW rmmbq0.4 rmmbqs.1 mulcld wph cC cW
      rmmbq0.4 rmmbq0.5 rmmbqs.1 rmmbqs.2 rmblrtlt rmmbcl sqrtcld wph cR cC cW
      cmul co cmin co c1 cR cC cW cmul co cmul co cmin co cdiv co wph cR cC cW
      cmul co rmmbq0.1 wph cc0 cR wph 0red rmmbq0.1 rmmbq0.2 ltled rmmbq0.3
      wph cC cW rmmbq0.4 rmmbqs.1 mulcld wph cC cW rmmbq0.4 rmmbq0.5 rmmbqs.1
      rmmbqs.2 rmblrtlt rmmbcl sqsqrtd rmmbri $.
$}

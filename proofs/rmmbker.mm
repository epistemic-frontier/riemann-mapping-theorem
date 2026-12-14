${
  $d x A $.
  rmmbker.1 $e |- ( ph -> A e. ( CC \ { 0 } ) ) $.
  $( The Cauchy kernel at a point of the punctured plane. $)
  rmmbkerfv $p |- ( ph -> ( ( x e. ( CC \ { 0 } ) |-> ( 1 / x ) ) ` A ) = ( 1
    / A ) ) $=
    wph vx cA c1 vx cv cdiv co c1 cA cdiv co cc cc0 csn cdif vx cc cc0 csn
      cdif c1 vx cv cdiv co cmpt cc vx cc cc0 csn cdif c1 vx cv cdiv co cmpt
      eqid vx cv cA c1 cdiv oveq2 rmmbker.1 wph c1 cA wph 1cnd wph cA cc wcel
      cA cc0 wne wph cA cc cc0 csn cdif wcel cA cc wcel cA cc0 wne wa
      rmmbker.1 cA cc cc0 eldifsn sylib simpld wph cA cc wcel cA cc0 wne wph
      cA cc cc0 csn cdif wcel cA cc wcel cA cc0 wne wa rmmbker.1 cA cc cc0
      eldifsn sylib simprd divcld fvmptd3 $.
  $( The Cauchy kernel has complex values away from its pole. $)
  rmmbkercl $p |- ( ph -> ( ( x e. ( CC \ { 0 } ) |-> ( 1 / x ) ) ` A ) e. CC
    ) $=
    wph cA vx cc cc0 csn cdif c1 vx cv cdiv co cmpt cfv c1 cA cdiv co cc wph
      vx cA rmmbker.1 rmmbkerfv wph c1 cA wph 1cnd wph cA cc wcel cA cc0 wne
      wph cA cc cc0 csn cdif wcel cA cc wcel cA cc0 wne wa rmmbker.1 cA cc cc0
      eldifsn sylib simpld wph cA cc wcel cA cc0 wne wph cA cc cc0 csn cdif
      wcel cA cc wcel cA cc0 wne wa rmmbker.1 cA cc cc0 eldifsn sylib simprd
      divcld eqeltrd $.
  $( Component of the Cauchy kernel via the conjugate and the squared modulus.
    $)
  rmmbkre $p |- ( ph -> ( Re ` ( ( x e. ( CC \ { 0 } ) |-> ( 1 / x ) ) ` A ) )
    = ( ( Re ` A ) / ( ( abs ` A ) ^ 2 ) ) ) $=
    wph cA vx cc cc0 csn cdif c1 vx cv cdiv co cmpt cfv cre cfv cA ccj cfv cA
      cabs cfv c2 cexp co cdiv co cre cfv cA ccj cfv cre cfv cA cabs cfv c2
      cexp co cdiv co cA cre cfv cA cabs cfv c2 cexp co cdiv co wph cA vx cc
      cc0 csn cdif c1 vx cv cdiv co cmpt cfv cA ccj cfv cA cabs cfv c2 cexp co
      cdiv co cre wph cA vx cc cc0 csn cdif c1 vx cv cdiv co cmpt cfv c1 cA
      cdiv co cA ccj cfv cA cabs cfv c2 cexp co cdiv co wph vx cA rmmbker.1
      rmmbkerfv wph cA cc wcel cA cc0 wne c1 cA cdiv co cA ccj cfv cA cabs cfv
      c2 cexp co cdiv co wceq wph cA cc wcel cA cc0 wne wph cA cc cc0 csn cdif
      wcel cA cc wcel cA cc0 wne wa rmmbker.1 cA cc cc0 eldifsn sylib simpld
      wph cA cc wcel cA cc0 wne wph cA cc cc0 csn cdif wcel cA cc wcel cA cc0
      wne wa rmmbker.1 cA cc cc0 eldifsn sylib simprd cA recval syl2anc eqtrd
      fveq2d wph cA cabs cfv c2 cexp co cA ccj cfv wph cA cabs cfv wph cA wph
      cA cc wcel cA cc0 wne wph cA cc cc0 csn cdif wcel cA cc wcel cA cc0 wne
      wa rmmbker.1 cA cc cc0 eldifsn sylib simpld abscld resqcld wph cA wph cA
      cc wcel cA cc0 wne wph cA cc cc0 csn cdif wcel cA cc wcel cA cc0 wne wa
      rmmbker.1 cA cc cc0 eldifsn sylib simpld cjcld wph cA cabs cfv c2 cexp
      co cc0 wne cA cabs cfv cc0 wne wph cA wph cA cc wcel cA cc0 wne wph cA
      cc cc0 csn cdif wcel cA cc wcel cA cc0 wne wa rmmbker.1 cA cc cc0
      eldifsn sylib simpld wph cA cc wcel cA cc0 wne wph cA cc cc0 csn cdif
      wcel cA cc wcel cA cc0 wne wa rmmbker.1 cA cc cc0 eldifsn sylib simprd
      absne0d wph cA cabs cfv cc wcel cA cabs cfv c2 cexp co cc0 wne cA cabs
      cfv cc0 wne wb wph cA cabs cfv wph cA wph cA cc wcel cA cc0 wne wph cA
      cc cc0 csn cdif wcel cA cc wcel cA cc0 wne wa rmmbker.1 cA cc cc0
      eldifsn sylib simpld abscld recnd cA cabs cfv sqne0 syl mpbird redivd
      wph cA ccj cfv cre cfv cA cre cfv cA cabs cfv c2 cexp co cdiv wph cA wph
      cA cc wcel cA cc0 wne wph cA cc cc0 csn cdif wcel cA cc wcel cA cc0 wne
      wa rmmbker.1 cA cc cc0 eldifsn sylib simpld recjd oveq1d 3eqtrd $.
  $( Component of the Cauchy kernel via the conjugate and the squared modulus.
    $)
  rmmbkim $p |- ( ph -> ( Im ` ( ( x e. ( CC \ { 0 } ) |-> ( 1 / x ) ) ` A ) )
    = ( -u ( Im ` A ) / ( ( abs ` A ) ^ 2 ) ) ) $=
    wph cA vx cc cc0 csn cdif c1 vx cv cdiv co cmpt cfv cim cfv cA ccj cfv cA
      cabs cfv c2 cexp co cdiv co cim cfv cA ccj cfv cim cfv cA cabs cfv c2
      cexp co cdiv co cA cim cfv cneg cA cabs cfv c2 cexp co cdiv co wph cA vx
      cc cc0 csn cdif c1 vx cv cdiv co cmpt cfv cA ccj cfv cA cabs cfv c2 cexp
      co cdiv co cim wph cA vx cc cc0 csn cdif c1 vx cv cdiv co cmpt cfv c1 cA
      cdiv co cA ccj cfv cA cabs cfv c2 cexp co cdiv co wph vx cA rmmbker.1
      rmmbkerfv wph cA cc wcel cA cc0 wne c1 cA cdiv co cA ccj cfv cA cabs cfv
      c2 cexp co cdiv co wceq wph cA cc wcel cA cc0 wne wph cA cc cc0 csn cdif
      wcel cA cc wcel cA cc0 wne wa rmmbker.1 cA cc cc0 eldifsn sylib simpld
      wph cA cc wcel cA cc0 wne wph cA cc cc0 csn cdif wcel cA cc wcel cA cc0
      wne wa rmmbker.1 cA cc cc0 eldifsn sylib simprd cA recval syl2anc eqtrd
      fveq2d wph cA cabs cfv c2 cexp co cA ccj cfv wph cA cabs cfv wph cA wph
      cA cc wcel cA cc0 wne wph cA cc cc0 csn cdif wcel cA cc wcel cA cc0 wne
      wa rmmbker.1 cA cc cc0 eldifsn sylib simpld abscld resqcld wph cA wph cA
      cc wcel cA cc0 wne wph cA cc cc0 csn cdif wcel cA cc wcel cA cc0 wne wa
      rmmbker.1 cA cc cc0 eldifsn sylib simpld cjcld wph cA cabs cfv c2 cexp
      co cc0 wne cA cabs cfv cc0 wne wph cA wph cA cc wcel cA cc0 wne wph cA
      cc cc0 csn cdif wcel cA cc wcel cA cc0 wne wa rmmbker.1 cA cc cc0
      eldifsn sylib simpld wph cA cc wcel cA cc0 wne wph cA cc cc0 csn cdif
      wcel cA cc wcel cA cc0 wne wa rmmbker.1 cA cc cc0 eldifsn sylib simprd
      absne0d wph cA cabs cfv cc wcel cA cabs cfv c2 cexp co cc0 wne cA cabs
      cfv cc0 wne wb wph cA cabs cfv wph cA wph cA cc wcel cA cc0 wne wph cA
      cc cc0 csn cdif wcel cA cc wcel cA cc0 wne wa rmmbker.1 cA cc cc0
      eldifsn sylib simpld abscld recnd cA cabs cfv sqne0 syl mpbird imdivd
      wph cA ccj cfv cim cfv cA cim cfv cneg cA cabs cfv c2 cexp co cdiv wph
      cA wph cA cc wcel cA cc0 wne wph cA cc cc0 csn cdif wcel cA cc wcel cA
      cc0 wne wa rmmbker.1 cA cc cc0 eldifsn sylib simpld imcjd oveq1d 3eqtrd
      $.
$}

${
  rmmbpxn.1 $e |- ( ph -> X e. RR ) $.
  rmmbpxn.2 $e |- ( ph -> Y e. RR ) $.
  rmmbpxn.3 $e |- ( ph -> X =/= 0 ) $.
  $( A point with nonzero coordinate lies in the punctured plane. $)
  rmmbpxn $p |- ( ph -> ( X + ( _i x. Y ) ) e. ( CC \ { 0 } ) ) $=
    wph cX ci cY cmul co caddc co cc cc0 wph cX ci cY cmul co wph cX rmmbpxn.1
      recnd wph ci cY ci cc wcel wph axicn a1i wph cY rmmbpxn.2 recnd mulcld
      addcld wph cX ci cY cmul co caddc co cre cfv cc0 wne cX ci cY cmul co
      caddc co cc0 wne wph cX ci cY cmul co caddc co cre cfv cX cc0 wph cX cY
      rmmbpxn.1 rmmbpxn.2 crred rmmbpxn.3 eqnetrd cX ci cY cmul co caddc co
      cc0 cX ci cY cmul co caddc co cre cfv cc0 cX ci cY cmul co caddc co cc0
      wceq cX ci cY cmul co caddc co cre cfv cc0 cre cfv cc0 cX ci cY cmul co
      caddc co cc0 cre fveq2 re0 eqtrdi necon3i syl eldifsnd $.
$}

${
  rmmbpyn.1 $e |- ( ph -> X e. RR ) $.
  rmmbpyn.2 $e |- ( ph -> Y e. RR ) $.
  rmmbpyn.3 $e |- ( ph -> Y =/= 0 ) $.
  $( A point with nonzero coordinate lies in the punctured plane. $)
  rmmbpyn $p |- ( ph -> ( X + ( _i x. Y ) ) e. ( CC \ { 0 } ) ) $=
    wph cX ci cY cmul co caddc co cc cc0 wph cX ci cY cmul co wph cX rmmbpyn.1
      recnd wph ci cY ci cc wcel wph axicn a1i wph cY rmmbpyn.2 recnd mulcld
      addcld wph cX ci cY cmul co caddc co cim cfv cc0 wne cX ci cY cmul co
      caddc co cc0 wne wph cX ci cY cmul co caddc co cim cfv cY cc0 wph cX cY
      rmmbpyn.1 rmmbpyn.2 crimd rmmbpyn.3 eqnetrd cX ci cY cmul co caddc co
      cc0 cX ci cY cmul co caddc co cim cfv cc0 cX ci cY cmul co caddc co cc0
      wceq cX ci cY cmul co caddc co cim cfv cc0 cim cfv cc0 cX ci cY cmul co
      caddc co cc0 cim fveq2 im0 eqtrdi necon3i syl eldifsnd $.
$}

${
  rmmbprof.1 $e |- ( ph -> R e. RR+ ) $.
  rmmbprof.2 $e |- ( ph -> T e. RR ) $.
  $( Positivity of the common denominator. $)
  rmmbprpos $p |- ( ph -> ( ( T ^ 2 ) + ( R ^ 2 ) ) e. RR+ ) $=
    wph cT c2 cexp co cR c2 cexp co caddc co wph cT c2 cexp co cR c2 cexp co
      wph cT rmmbprof.2 resqcld wph cR c2 cexp co wph cR cr wcel cR cc0 wne cR
      c2 cexp co crp wcel wph cR rmmbprof.1 rpred wph cR rmmbprof.1 rpne0d cR
      sqn0rp syl2anc rpred readdcld wph cc0 cT c2 cexp co cT c2 cexp co cR c2
      cexp co caddc co wph 0red wph cT rmmbprof.2 resqcld wph cT c2 cexp co cR
      c2 cexp co wph cT rmmbprof.2 resqcld wph cR c2 cexp co wph cR cr wcel cR
      cc0 wne cR c2 cexp co crp wcel wph cR rmmbprof.1 rpred wph cR rmmbprof.1
      rpne0d cR sqn0rp syl2anc rpred readdcld wph cT rmmbprof.2 sqge0d wph cT
      c2 cexp co cR c2 cexp co wph cT rmmbprof.2 resqcld wph cR cr wcel cR cc0
      wne cR c2 cexp co crp wcel wph cR rmmbprof.1 rpred wph cR rmmbprof.1
      rpne0d cR sqn0rp syl2anc ltaddrpd lelttrd elrpd $.
  $( The common profile of all four sides is positive. $)
  rmmbprcl $p |- ( ph -> ( R / ( ( T ^ 2 ) + ( R ^ 2 ) ) ) e. RR+ ) $=
    wph cR cT c2 cexp co cR c2 cexp co caddc co rmmbprof.1 wph cR cT
      rmmbprof.1 rmmbprof.2 rmmbprpos rpdivcld $.
  rmmbprof.3 $e |- ( ph -> ( T ^ 2 ) <_ ( R ^ 2 ) ) $.
  $( On a side of the square the common profile is bounded below by the
    reciprocal of the side length. $)
  rmmbprle $p |- ( ph -> ( 1 / ( 2 x. R ) ) <_ ( R / ( ( T ^ 2 ) + ( R ^ 2 ) )
    ) ) $=
    wph c1 c2 cR cmul co cdiv co cR cR c2 cexp co cR c2 cexp co caddc co cdiv
      co cR cT c2 cexp co cR c2 cexp co caddc co cdiv co cle wph cR c1 cmul co
      cR c2 cR cmul co cmul co cdiv co c1 c2 cR cmul co cdiv co cR cR c2 cexp
      co cR c2 cexp co caddc co cdiv co wph c1 c2 cR cmul co cR wph 1cnd wph
      c2 cR cmul co wph c2 cR c2 crp wcel wph 2rp a1i rmmbprof.1 rpmulcld
      rpcnd wph cR rmmbprof.1 rpcnd wph c2 cR cmul co wph c2 cR c2 crp wcel
      wph 2rp a1i rmmbprof.1 rpmulcld rpne0d wph cR rmmbprof.1 rpne0d divcan5d
      wph cR c1 cmul co cR cR c2 cR cmul co cmul co cR c2 cexp co cR c2 cexp
      co caddc co cdiv wph cR wph cR rmmbprof.1 rpcnd mulridd wph cR c2 cR
      cmul co cmul co c2 cR cR cmul co cmul co c2 cR c2 cexp co cmul co cR c2
      cexp co cR c2 cexp co caddc co wph cR c2 cR wph cR rmmbprof.1 rpcnd wph
      2cnd wph cR rmmbprof.1 rpcnd mul12d wph cR cR cmul co cR c2 cexp co c2
      cmul wph cR c2 cexp co cR cR cmul co wph cR wph cR rmmbprof.1 rpcnd
      sqvald eqcomd oveq2d wph cR c2 cexp co wph cR wph cR rmmbprof.1 rpcnd
      sqcld 2timesd 3eqtrd oveq12d eqtr3d wph cT c2 cexp co cR c2 cexp co
      caddc co cR c2 cexp co cR c2 cexp co caddc co cle wbr cR cR c2 cexp co
      cR c2 cexp co caddc co cdiv co cR cT c2 cexp co cR c2 cexp co caddc co
      cdiv co cle wbr wph cT c2 cexp co cR c2 cexp co cle wbr cT c2 cexp co cR
      c2 cexp co caddc co cR c2 cexp co cR c2 cexp co caddc co cle wbr
      rmmbprof.3 wph cT c2 cexp co cR c2 cexp co cR c2 cexp co wph cT
      rmmbprof.2 resqcld wph cR c2 cexp co wph cR cr wcel cR cc0 wne cR c2
      cexp co crp wcel wph cR rmmbprof.1 rpred wph cR rmmbprof.1 rpne0d cR
      sqn0rp syl2anc rpred wph cR c2 cexp co wph cR cr wcel cR cc0 wne cR c2
      cexp co crp wcel wph cR rmmbprof.1 rpred wph cR rmmbprof.1 rpne0d cR
      sqn0rp syl2anc rpred leadd1d mpbid wph cT c2 cexp co cR c2 cexp co caddc
      co cR c2 cexp co cR c2 cexp co caddc co cR wph cR cT rmmbprof.1
      rmmbprof.2 rmmbprpos wph cR c2 cexp co cR c2 cexp co wph cR cr wcel cR
      cc0 wne cR c2 cexp co crp wcel wph cR rmmbprof.1 rpred wph cR rmmbprof.1
      rpne0d cR sqn0rp syl2anc wph cR cr wcel cR cc0 wne cR c2 cexp co crp
      wcel wph cR rmmbprof.1 rpred wph cR rmmbprof.1 rpne0d cR sqn0rp syl2anc
      rpaddcld rmmbprof.1 lediv2d mpbid eqbrtrd $.
$}

${
  $d x R $.
  $d x T $.
  rmmbkp.1 $e |- ( ph -> R e. RR+ ) $.
  rmmbkp.2 $e |- ( ph -> T e. RR ) $.
  $( This edge of the square avoids the pole. $)
  rmmbkp1 $p |- ( ph -> ( T + ( _i x. -u R ) ) e. ( CC \ { 0 } ) ) $=
    wph cT cR cneg rmmbkp.2 wph cR wph cR rmmbkp.1 rpred renegcld wph cR wph
      cR rmmbkp.1 rpcnd wph cR rmmbkp.1 rpne0d negne0d rmmbpyn $.
  $( Real or imaginary component of the kernel on the indicated side before
    orientation. $)
  rmmbkp1v $p |- ( ph -> ( Im ` ( ( x e. ( CC \ { 0 } ) |-> ( 1 / x ) ) ` ( T
    + ( _i x. -u R ) ) ) ) = ( R / ( ( T ^ 2 ) + ( R ^ 2 ) ) ) ) $=
    wph cT ci cR cneg cmul co caddc co vx cc cc0 csn cdif c1 vx cv cdiv co
      cmpt cfv cim cfv cT ci cR cneg cmul co caddc co cim cfv cneg cT ci cR
      cneg cmul co caddc co cabs cfv c2 cexp co cdiv co cR cT c2 cexp co cR c2
      cexp co caddc co cdiv co wph vx cT ci cR cneg cmul co caddc co wph cR cT
      rmmbkp.1 rmmbkp.2 rmmbkp1 rmmbkim wph cT ci cR cneg cmul co caddc co cim
      cfv cneg cR cT ci cR cneg cmul co caddc co cabs cfv c2 cexp co cT c2
      cexp co cR c2 cexp co caddc co cdiv wph cT ci cR cneg cmul co caddc co
      cim cfv cneg cR cneg cneg cR wph cT ci cR cneg cmul co caddc co cim cfv
      cR cneg wph cT cR cneg rmmbkp.2 wph cR wph cR rmmbkp.1 rpred renegcld
      crimd negeqd wph cR wph cR rmmbkp.1 rpcnd negnegd eqtrd wph cT ci cR
      cneg cmul co caddc co cabs cfv c2 cexp co cT c2 cexp co cR cneg c2 cexp
      co caddc co cT c2 cexp co cR c2 cexp co caddc co wph cT cr wcel cR cneg
      cr wcel cT ci cR cneg cmul co caddc co cabs cfv c2 cexp co cT c2 cexp co
      cR cneg c2 cexp co caddc co wceq rmmbkp.2 wph cR wph cR rmmbkp.1 rpred
      renegcld cT cR cneg absreimsq syl2anc wph cR cneg c2 cexp co cR c2 cexp
      co cT c2 cexp co caddc wph cR wph cR rmmbkp.1 rpcnd sqnegd oveq2d eqtrd
      oveq12d eqtrd $.
  $( This edge of the square avoids the pole. $)
  rmmbkp2 $p |- ( ph -> ( T + ( _i x. R ) ) e. ( CC \ { 0 } ) ) $=
    wph cT cR rmmbkp.2 wph cR rmmbkp.1 rpred wph cR rmmbkp.1 rpne0d rmmbpyn $.
  $( Real or imaginary component of the kernel on the indicated side before
    orientation. $)
  rmmbkp2v $p |- ( ph -> ( Im ` ( ( x e. ( CC \ { 0 } ) |-> ( 1 / x ) ) ` ( T
    + ( _i x. R ) ) ) ) = -u ( R / ( ( T ^ 2 ) + ( R ^ 2 ) ) ) ) $=
    wph cT ci cR cmul co caddc co vx cc cc0 csn cdif c1 vx cv cdiv co cmpt cfv
      cim cfv cR cneg cT c2 cexp co cR c2 cexp co caddc co cdiv co cR cT c2
      cexp co cR c2 cexp co caddc co cdiv co cneg wph cT ci cR cmul co caddc
      co vx cc cc0 csn cdif c1 vx cv cdiv co cmpt cfv cim cfv cT ci cR cmul co
      caddc co cim cfv cneg cT ci cR cmul co caddc co cabs cfv c2 cexp co cdiv
      co cR cneg cT c2 cexp co cR c2 cexp co caddc co cdiv co wph vx cT ci cR
      cmul co caddc co wph cR cT rmmbkp.1 rmmbkp.2 rmmbkp2 rmmbkim wph cT ci
      cR cmul co caddc co cim cfv cneg cR cneg cT ci cR cmul co caddc co cabs
      cfv c2 cexp co cT c2 cexp co cR c2 cexp co caddc co cdiv wph cT ci cR
      cmul co caddc co cim cfv cR wph cT cR rmmbkp.2 wph cR rmmbkp.1 rpred
      crimd negeqd wph cT cr wcel cR cr wcel cT ci cR cmul co caddc co cabs
      cfv c2 cexp co cT c2 cexp co cR c2 cexp co caddc co wceq rmmbkp.2 wph cR
      rmmbkp.1 rpred cT cR absreimsq syl2anc oveq12d eqtrd wph cR cT c2 cexp
      co cR c2 cexp co caddc co wph cR rmmbkp.1 rpcnd wph cT c2 cexp co cR c2
      cexp co caddc co wph cR cT rmmbkp.1 rmmbkp.2 rmmbprpos rpcnd wph cT c2
      cexp co cR c2 cexp co caddc co wph cR cT rmmbkp.1 rmmbkp.2 rmmbprpos
      rpne0d divnegd eqtr4d $.
  $( This edge of the square avoids the pole. $)
  rmmbkp3 $p |- ( ph -> ( R + ( _i x. T ) ) e. ( CC \ { 0 } ) ) $=
    wph cR cT wph cR rmmbkp.1 rpred rmmbkp.2 wph cR rmmbkp.1 rpne0d rmmbpxn $.
  $( Real or imaginary component of the kernel on the indicated side before
    orientation. $)
  rmmbkp3v $p |- ( ph -> ( Re ` ( ( x e. ( CC \ { 0 } ) |-> ( 1 / x ) ) ` ( R
    + ( _i x. T ) ) ) ) = ( R / ( ( T ^ 2 ) + ( R ^ 2 ) ) ) ) $=
    wph cR ci cT cmul co caddc co vx cc cc0 csn cdif c1 vx cv cdiv co cmpt cfv
      cre cfv cR ci cT cmul co caddc co cre cfv cR ci cT cmul co caddc co cabs
      cfv c2 cexp co cdiv co cR cT c2 cexp co cR c2 cexp co caddc co cdiv co
      wph vx cR ci cT cmul co caddc co wph cR cT rmmbkp.1 rmmbkp.2 rmmbkp3
      rmmbkre wph cR ci cT cmul co caddc co cre cfv cR cR ci cT cmul co caddc
      co cabs cfv c2 cexp co cT c2 cexp co cR c2 cexp co caddc co cdiv wph cR
      cT wph cR rmmbkp.1 rpred rmmbkp.2 crred wph cR ci cT cmul co caddc co
      cabs cfv c2 cexp co cR c2 cexp co cT c2 cexp co caddc co cT c2 cexp co
      cR c2 cexp co caddc co wph cR cr wcel cT cr wcel cR ci cT cmul co caddc
      co cabs cfv c2 cexp co cR c2 cexp co cT c2 cexp co caddc co wceq wph cR
      rmmbkp.1 rpred rmmbkp.2 cR cT absreimsq syl2anc wph cR c2 cexp co cT c2
      cexp co wph cR wph cR rmmbkp.1 rpcnd sqcld wph cT wph cT rmmbkp.2 recnd
      sqcld addcomd eqtrd oveq12d eqtrd $.
  $( This edge of the square avoids the pole. $)
  rmmbkp4 $p |- ( ph -> ( -u R + ( _i x. T ) ) e. ( CC \ { 0 } ) ) $=
    wph cR cneg cT wph cR wph cR rmmbkp.1 rpred renegcld rmmbkp.2 wph cR wph
      cR rmmbkp.1 rpcnd wph cR rmmbkp.1 rpne0d negne0d rmmbpxn $.
  $( Real or imaginary component of the kernel on the indicated side before
    orientation. $)
  rmmbkp4v $p |- ( ph -> ( Re ` ( ( x e. ( CC \ { 0 } ) |-> ( 1 / x ) ) ` ( -u
    R + ( _i x. T ) ) ) ) = -u ( R / ( ( T ^ 2 ) + ( R ^ 2 ) ) ) ) $=
    wph cR cneg ci cT cmul co caddc co vx cc cc0 csn cdif c1 vx cv cdiv co
      cmpt cfv cre cfv cR cneg cT c2 cexp co cR c2 cexp co caddc co cdiv co cR
      cT c2 cexp co cR c2 cexp co caddc co cdiv co cneg wph cR cneg ci cT cmul
      co caddc co vx cc cc0 csn cdif c1 vx cv cdiv co cmpt cfv cre cfv cR cneg
      ci cT cmul co caddc co cre cfv cR cneg ci cT cmul co caddc co cabs cfv
      c2 cexp co cdiv co cR cneg cT c2 cexp co cR c2 cexp co caddc co cdiv co
      wph vx cR cneg ci cT cmul co caddc co wph cR cT rmmbkp.1 rmmbkp.2
      rmmbkp4 rmmbkre wph cR cneg ci cT cmul co caddc co cre cfv cR cneg cR
      cneg ci cT cmul co caddc co cabs cfv c2 cexp co cT c2 cexp co cR c2 cexp
      co caddc co cdiv wph cR cneg cT wph cR wph cR rmmbkp.1 rpred renegcld
      rmmbkp.2 crred wph cR cneg ci cT cmul co caddc co cabs cfv c2 cexp co cR
      c2 cexp co cT c2 cexp co caddc co cT c2 cexp co cR c2 cexp co caddc co
      wph cR cneg ci cT cmul co caddc co cabs cfv c2 cexp co cR cneg c2 cexp
      co cT c2 cexp co caddc co cR c2 cexp co cT c2 cexp co caddc co wph cR
      cneg cr wcel cT cr wcel cR cneg ci cT cmul co caddc co cabs cfv c2 cexp
      co cR cneg c2 cexp co cT c2 cexp co caddc co wceq wph cR wph cR rmmbkp.1
      rpred renegcld rmmbkp.2 cR cneg cT absreimsq syl2anc wph cR cneg c2 cexp
      co cR c2 cexp co cT c2 cexp co caddc wph cR wph cR rmmbkp.1 rpcnd sqnegd
      oveq1d eqtrd wph cR c2 cexp co cT c2 cexp co wph cR wph cR rmmbkp.1
      rpcnd sqcld wph cT wph cT rmmbkp.2 recnd sqcld addcomd eqtrd oveq12d
      eqtrd wph cR cT c2 cexp co cR c2 cexp co caddc co wph cR rmmbkp.1 rpcnd
      wph cT c2 cexp co cR c2 cexp co caddc co wph cR cT rmmbkp.1 rmmbkp.2
      rmmbprpos rpcnd wph cT c2 cexp co cR c2 cexp co caddc co wph cR cT
      rmmbkp.1 rmmbkp.2 rmmbprpos rpne0d divnegd eqtr4d $.
$}

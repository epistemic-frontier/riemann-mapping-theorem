${
  rmexabsop.1 $e |- ( ph -> A e. CC ) $.
  rmexabsop.2 $e |- ( ph -> B e. CC ) $.
  rmexabsop.3 $e |- ( ph -> M e. RR ) $.
  rmexabsop.4 $e |- ( ph -> ( abs ` A ) <_ M ) $.
  rmexabsop.5 $e |- ( ph -> ( abs ` B ) <_ M ) $.
  $( Estimate a sum or difference using the common modulus bound. $)
  rmexabsadd $p |- ( ph -> ( abs ` ( A + B ) ) <_ ( M + M ) ) $=
    wph cA cB caddc co cabs cfv cA cabs cfv cB cabs cfv caddc co cM cM caddc
      co wph cA cB caddc co wph cA cB rmexabsop.1 rmexabsop.2 addcld abscld
      wph cA cabs cfv cB cabs cfv wph cA rmexabsop.1 abscld wph cB rmexabsop.2
      abscld readdcld wph cM cM rmexabsop.3 rmexabsop.3 readdcld wph cA cB
      rmexabsop.1 rmexabsop.2 abstrid wph cA cabs cfv cB cabs cfv cM cM wph cA
      rmexabsop.1 abscld wph cB rmexabsop.2 abscld rmexabsop.3 rmexabsop.3
      rmexabsop.4 rmexabsop.5 le2addd letrd $.
  $( Estimate a sum or difference using the common modulus bound. $)
  rmexabssub $p |- ( ph -> ( abs ` ( A - B ) ) <_ ( M + M ) ) $=
    wph cA cB cmin co cabs cfv cA cabs cfv cB cabs cfv caddc co cM cM caddc co
      wph cA cB cmin co wph cA cB rmexabsop.1 rmexabsop.2 subcld abscld wph cA
      cabs cfv cB cabs cfv wph cA rmexabsop.1 abscld wph cB rmexabsop.2 abscld
      readdcld wph cM cM rmexabsop.3 rmexabsop.3 readdcld wph cA cB
      rmexabsop.1 rmexabsop.2 abs2dif2d wph cA cabs cfv cB cabs cfv cM cM wph
      cA rmexabsop.1 abscld wph cB rmexabsop.2 abscld rmexabsop.3 rmexabsop.3
      rmexabsop.4 rmexabsop.5 le2addd letrd $.
$}

${
  rmexiab.1 $e |- ( ph -> A e. CC ) $.
  $( Multiplication by the imaginary unit preserves modulus. $)
  rmexiab $p |- ( ph -> ( abs ` ( _i x. A ) ) = ( abs ` A ) ) $=
    wph ci cA cmul co cabs cfv ci cabs cfv cA cabs cfv cmul co c1 cA cabs cfv
      cmul co cA cabs cfv wph ci cA ci cc wcel wph ax-icn a1i rmexiab.1
      absmuld wph ci cabs cfv c1 cA cabs cfv cmul ci cabs cfv c1 wceq wph absi
      a1i oveq1d wph cA cabs cfv wph cA cabs cfv wph cA rmexiab.1 abscld recnd
      mullidd 3eqtrd $.
$}

${
  rmexquad.1 $e |- ( ph -> R e. RR ) $.
  rmexquad.2 $e |- ( ph -> M e. RR ) $.
  $( A common length times bound occurs four times in a square contour. $)
  rmexquad $p |- ( ph -> ( ( 4 x. R ) x. M ) = ( ( ( R x. M ) + ( R x. M ) ) +
    ( ( R x. M ) + ( R x. M ) ) ) ) $=
    wph c4 cR cmul co cM cmul co c2 c2 cmul co cR cM cmul co cmul co cR cM
      cmul co cR cM cmul co caddc co cR cM cmul co cR cM cmul co caddc co
      caddc co wph c4 cR cmul co cM cmul co c4 cR cM cmul co cmul co c2 c2
      cmul co cR cM cmul co cmul co wph c4 cR cM c4 cc wcel wph 4cn a1i wph cR
      rmexquad.1 recnd wph cM rmexquad.2 recnd mulassd wph c2 c2 cmul co c4 cR
      cM cmul co cmul c2 c2 cmul co c4 wceq wph 2t2e4 a1i oveq1d eqtr4d wph c2
      c2 cmul co cR cM cmul co cmul co c2 c2 cR cM cmul co cmul co cmul co c2
      cR cM cmul co cR cM cmul co caddc co cmul co cR cM cmul co cR cM cmul co
      caddc co cR cM cmul co cR cM cmul co caddc co caddc co wph c2 c2 cR cM
      cmul co wph 2cnd wph 2cnd wph cR cM wph cR rmexquad.1 recnd wph cM
      rmexquad.2 recnd mulcld mulassd wph c2 cR cM cmul co cmul co cR cM cmul
      co cR cM cmul co caddc co c2 cmul wph cR cM cmul co wph cR cM wph cR
      rmexquad.1 recnd wph cM rmexquad.2 recnd mulcld 2timesd oveq2d wph cR cM
      cmul co cR cM cmul co caddc co wph cR cM cmul co cR cM cmul co wph cR cM
      wph cR rmexquad.1 recnd wph cM rmexquad.2 recnd mulcld wph cR cM wph cR
      rmexquad.1 recnd wph cM rmexquad.2 recnd mulcld addcld 2timesd 3eqtrd
      eqtrd $.
$}

${
  rmexorientb.1 $e |- ( ph -> R e. RR ) $.
  rmexorientb.2 $e |- ( ph -> M e. RR ) $.
  rmexorientb.3 $e |- ( ph -> A e. CC ) $.
  rmexorientb.4 $e |- ( ph -> B e. CC ) $.
  rmexorientb.5 $e |- ( ph -> C e. CC ) $.
  rmexorientb.6 $e |- ( ph -> D e. CC ) $.
  rmexorientb.7 $e |- ( ph -> ( abs ` A ) <_ ( R x. M ) ) $.
  rmexorientb.8 $e |- ( ph -> ( abs ` B ) <_ ( R x. M ) ) $.
  rmexorientb.9 $e |- ( ph -> ( abs ` C ) <_ ( R x. M ) ) $.
  rmexorientb.10 $e |- ( ph -> ( abs ` D ) <_ ( R x. M ) ) $.
  $( Triangle inequality for the oriented sum of four edge integrals. $)
  rmexorientb $p |- ( ph -> ( abs ` ( ( A - B ) + ( _i x. ( C - D ) ) ) ) <_ (
    ( 4 x. R ) x. M ) ) $=
    wph cA cB cmin co ci cC cD cmin co cmul co caddc co cabs cfv cR cM cmul co
      cR cM cmul co caddc co cR cM cmul co cR cM cmul co caddc co caddc co c4
      cR cmul co cM cmul co cle wph cA cB cmin co ci cC cD cmin co cmul co cR
      cM cmul co cR cM cmul co caddc co wph cA cB rmexorientb.3 rmexorientb.4
      subcld wph ci cC cD cmin co ci cc wcel wph ax-icn a1i wph cC cD
      rmexorientb.5 rmexorientb.6 subcld mulcld wph cR cM cmul co cR cM cmul
      co wph cR cM rmexorientb.1 rmexorientb.2 remulcld wph cR cM
      rmexorientb.1 rmexorientb.2 remulcld readdcld wph cA cB cR cM cmul co
      rmexorientb.3 rmexorientb.4 wph cR cM rmexorientb.1 rmexorientb.2
      remulcld rmexorientb.7 rmexorientb.8 rmexabssub wph ci cC cD cmin co
      cmul co cabs cfv cC cD cmin co cabs cfv cR cM cmul co cR cM cmul co
      caddc co cle wph cC cD cmin co wph cC cD rmexorientb.5 rmexorientb.6
      subcld rmexiab wph cC cD cR cM cmul co rmexorientb.5 rmexorientb.6 wph
      cR cM rmexorientb.1 rmexorientb.2 remulcld rmexorientb.9 rmexorientb.10
      rmexabssub eqbrtrd rmexabsadd wph cR cM rmexorientb.1 rmexorientb.2
      rmexquad breqtrrd $.
$}

${
  rmexlinop.1 $e |- ( ph -> A e. CC ) $.
  rmexlinop.2 $e |- ( ph -> B e. CC ) $.
  rmexlinop.3 $e |- ( ph -> C e. CC ) $.
  rmexlinop.4 $e |- ( ph -> D e. CC ) $.
  rmexlinop.5 $e |- ( ph -> P e. CC ) $.
  $( Regroup a linear combination of two edge terms. $)
  rmexlinadd $p |- ( ph -> ( ( A - ( P x. C ) ) + ( B - ( P x. D ) ) ) = ( ( A
    + B ) - ( P x. ( C + D ) ) ) ) $=
    wph cA cP cC cmul co cmin co cB cP cD cmul co cmin co caddc co cA cB caddc
      co cP cC cmul co cP cD cmul co caddc co cmin co cA cB caddc co cP cC cD
      caddc co cmul co cmin co wph cA cB caddc co cP cC cmul co cP cD cmul co
      caddc co cmin co cA cP cC cmul co cmin co cB cP cD cmul co cmin co caddc
      co wph cA cB cP cC cmul co cP cD cmul co rmexlinop.1 rmexlinop.2 wph cP
      cC rmexlinop.5 rmexlinop.3 mulcld wph cP cD rmexlinop.5 rmexlinop.4
      mulcld addsub4d eqcomd wph cP cC cD caddc co cmul co cP cC cmul co cP cD
      cmul co caddc co cA cB caddc co cmin wph cP cC cD rmexlinop.5
      rmexlinop.3 rmexlinop.4 adddid oveq2d eqtr4d $.
  $( Regroup a linear combination of two edge terms. $)
  rmexlinsub $p |- ( ph -> ( ( A - ( P x. C ) ) - ( B - ( P x. D ) ) ) = ( ( A
    - B ) - ( P x. ( C - D ) ) ) ) $=
    wph cA cP cC cmul co cmin co cB cP cD cmul co cmin co cmin co cA cB cmin
      co cP cC cmul co cP cD cmul co cmin co cmin co cA cB cmin co cP cC cD
      cmin co cmul co cmin co wph cA cP cC cmul co cB cP cD cmul co
      rmexlinop.1 wph cP cC rmexlinop.5 rmexlinop.3 mulcld rmexlinop.2 wph cP
      cD rmexlinop.5 rmexlinop.4 mulcld sub4d wph cP cC cD cmin co cmul co cP
      cC cmul co cP cD cmul co cmin co cA cB cmin co cmin wph cP cC cD
      rmexlinop.5 rmexlinop.3 rmexlinop.4 subdid oveq2d eqtr4d $.
$}

${
  rmexlini.1 $e |- ( ph -> A e. CC ) $.
  rmexlini.2 $e |- ( ph -> B e. CC ) $.
  rmexlini.3 $e |- ( ph -> P e. CC ) $.
  $( A complex scalar commutes with the orientation factor. $)
  rmexlini $p |- ( ph -> ( _i x. ( A - ( P x. B ) ) ) = ( ( _i x. A ) - ( P x.
    ( _i x. B ) ) ) ) $=
    wph ci cA cP cB cmul co cmin co cmul co ci cA cmul co ci cP cB cmul co
      cmul co cmin co ci cA cmul co cP ci cB cmul co cmul co cmin co wph ci cA
      cP cB cmul co ci cc wcel wph ax-icn a1i rmexlini.1 wph cP cB rmexlini.3
      rmexlini.2 mulcld subdid wph ci cP cB cmul co cmul co cP ci cB cmul co
      cmul co ci cA cmul co cmin wph ci cP cB ci cc wcel wph ax-icn a1i
      rmexlini.3 rmexlini.2 mul12d oveq2d eqtrd $.
$}

${
  rmexorientl.1 $e |- ( ph -> A e. CC ) $.
  rmexorientl.2 $e |- ( ph -> B e. CC ) $.
  rmexorientl.3 $e |- ( ph -> C e. CC ) $.
  rmexorientl.4 $e |- ( ph -> D e. CC ) $.
  rmexorientl.5 $e |- ( ph -> E e. CC ) $.
  rmexorientl.6 $e |- ( ph -> F e. CC ) $.
  rmexorientl.7 $e |- ( ph -> G e. CC ) $.
  rmexorientl.8 $e |- ( ph -> H e. CC ) $.
  rmexorientl.9 $e |- ( ph -> P e. CC ) $.
  $( The oriented sum is complex-linear in the four edge integrals. $)
  rmexorientl $p |- ( ph -> ( ( ( A - ( P x. E ) ) - ( B - ( P x. F ) ) ) + (
    _i x. ( ( C - ( P x. G ) ) - ( D - ( P x. H ) ) ) ) ) = ( ( ( A - B ) + (
    _i x. ( C - D ) ) ) - ( P x. ( ( E - F ) + ( _i x. ( G - H ) ) ) ) ) ) $=
    wph cA cP cE cmul co cmin co cB cP cF cmul co cmin co cmin co ci cC cP cG
      cmul co cmin co cD cP cH cmul co cmin co cmin co cmul co caddc co cA cB
      cmin co cP cE cF cmin co cmul co cmin co ci cC cD cmin co cmul co cP ci
      cG cH cmin co cmul co cmul co cmin co caddc co cA cB cmin co ci cC cD
      cmin co cmul co caddc co cP cE cF cmin co ci cG cH cmin co cmul co caddc
      co cmul co cmin co wph cA cP cE cmul co cmin co cB cP cF cmul co cmin co
      cmin co cA cB cmin co cP cE cF cmin co cmul co cmin co ci cC cP cG cmul
      co cmin co cD cP cH cmul co cmin co cmin co cmul co ci cC cD cmin co
      cmul co cP ci cG cH cmin co cmul co cmul co cmin co caddc wph cA cB cE
      cF cP rmexorientl.1 rmexorientl.2 rmexorientl.5 rmexorientl.6
      rmexorientl.9 rmexlinsub wph ci cC cP cG cmul co cmin co cD cP cH cmul
      co cmin co cmin co cmul co ci cC cD cmin co cP cG cH cmin co cmul co
      cmin co cmul co ci cC cD cmin co cmul co cP ci cG cH cmin co cmul co
      cmul co cmin co wph cC cP cG cmul co cmin co cD cP cH cmul co cmin co
      cmin co cC cD cmin co cP cG cH cmin co cmul co cmin co ci cmul wph cC cD
      cG cH cP rmexorientl.3 rmexorientl.4 rmexorientl.7 rmexorientl.8
      rmexorientl.9 rmexlinsub oveq2d wph cC cD cmin co cG cH cmin co cP wph
      cC cD rmexorientl.3 rmexorientl.4 subcld wph cG cH rmexorientl.7
      rmexorientl.8 subcld rmexorientl.9 rmexlini eqtrd oveq12d wph cA cB cmin
      co ci cC cD cmin co cmul co cE cF cmin co ci cG cH cmin co cmul co cP
      wph cA cB rmexorientl.1 rmexorientl.2 subcld wph ci cC cD cmin co ci cc
      wcel wph ax-icn a1i wph cC cD rmexorientl.3 rmexorientl.4 subcld mulcld
      wph cE cF rmexorientl.5 rmexorientl.6 subcld wph ci cG cH cmin co ci cc
      wcel wph ax-icn a1i wph cG cH rmexorientl.7 rmexorientl.8 subcld mulcld
      rmexorientl.9 rmexlinadd eqtrd $.
$}

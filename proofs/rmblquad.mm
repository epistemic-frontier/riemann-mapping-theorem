${
  rmblor.1 $e |- ( ph -> A e. CC ) $.
  rmblor.2 $e |- ( ph -> B e. CC ) $.
  rmblor.3 $e |- ( ph -> C e. CC ) $.
  rmblor.4 $e |- ( ph -> D e. CC ) $.
  $( Four complex edge integrals give a complex contour integral. $)
  rmblor $p |- ( ph -> ( ( A - B ) + ( _i x. ( C - D ) ) ) e. CC ) $=
    wph cA cB cmin co ci cC cD cmin co cmul co wph cA cB rmblor.1 rmblor.2
      subcld wph ci cC cD cmin co ci cc wcel wph ax-icn a1i wph cC cD rmblor.3
      rmblor.4 subcld mulcld addcld $.
  rmblsum.1 $e |- ( ph -> E e. CC ) $.
  rmblsum.2 $e |- ( ph -> F e. CC ) $.
  rmblsum.3 $e |- ( ph -> G e. CC ) $.
  rmblsum.4 $e |- ( ph -> H e. CC ) $.
  $( Collect horizontal and vertical terms separately. $)
  rmblorsum $p |- ( ph -> ( ( ( A - B ) + ( _i x. ( C - D ) ) ) + ( ( E - F )
    + ( _i x. ( G - H ) ) ) ) = ( ( ( A - B ) + ( E - F ) ) + ( _i x. ( ( C -
    D ) + ( G - H ) ) ) ) ) $=
    wph cA cB cmin co ci cC cD cmin co cmul co caddc co cE cF cmin co ci cG cH
      cmin co cmul co caddc co caddc co cA cB cmin co cE cF cmin co caddc co
      ci cC cD cmin co cmul co ci cG cH cmin co cmul co caddc co caddc co cA
      cB cmin co cE cF cmin co caddc co ci cC cD cmin co cG cH cmin co caddc
      co cmul co caddc co wph cA cB cmin co ci cC cD cmin co cmul co cE cF
      cmin co ci cG cH cmin co cmul co wph cA cB rmblor.1 rmblor.2 subcld wph
      ci cC cD cmin co ci cc wcel wph ax-icn a1i wph cC cD rmblor.3 rmblor.4
      subcld mulcld wph cE cF rmblsum.1 rmblsum.2 subcld wph ci cG cH cmin co
      ci cc wcel wph ax-icn a1i wph cG cH rmblsum.3 rmblsum.4 subcld mulcld
      add4d wph ci cC cD cmin co cG cH cmin co caddc co cmul co ci cC cD cmin
      co cmul co ci cG cH cmin co cmul co caddc co cA cB cmin co cE cF cmin co
      caddc co caddc wph ci cC cD cmin co cG cH cmin co ci cc wcel wph ax-icn
      a1i wph cC cD rmblor.3 rmblor.4 subcld wph cG cH rmblsum.3 rmblsum.4
      subcld adddid oveq2d eqtr4d $.
$}

${
  rmbljoin.1 $e |- ( ph -> A e. CC ) $.
  rmbljoin.2 $e |- ( ph -> B e. CC ) $.
  rmbljoin.3 $e |- ( ph -> C e. CC ) $.
  rmbljoin.4 $e |- ( ph -> D e. CC ) $.
  rmbljoin.5 $e |- ( ph -> E e. CC ) $.
  rmbljoin.6 $e |- ( ph -> F e. CC ) $.
  rmbljoin.7 $e |- ( ph -> G e. CC ) $.
  $( Horizontal juxtaposition cancels the common vertical edge. $)
  rmbljoinh $p |- ( ph -> ( ( ( A - B ) + ( _i x. ( C - D ) ) ) + ( ( E - F )
    + ( _i x. ( G - C ) ) ) ) = ( ( ( A + E ) - ( B + F ) ) + ( _i x. ( G - D
    ) ) ) ) $=
    wph cA cB cmin co ci cC cD cmin co cmul co caddc co cE cF cmin co ci cG cC
      cmin co cmul co caddc co caddc co cA cB cmin co cE cF cmin co caddc co
      ci cC cD cmin co cG cC cmin co caddc co cmul co caddc co cA cE caddc co
      cB cF caddc co cmin co ci cG cD cmin co cmul co caddc co wph cA cB cC cD
      cE cF cG cC rmbljoin.1 rmbljoin.2 rmbljoin.3 rmbljoin.4 rmbljoin.5
      rmbljoin.6 rmbljoin.7 rmbljoin.3 rmblorsum wph cA cB cmin co cE cF cmin
      co caddc co cA cE caddc co cB cF caddc co cmin co ci cC cD cmin co cG cC
      cmin co caddc co cmul co ci cG cD cmin co cmul co caddc wph cA cE caddc
      co cB cF caddc co cmin co cA cB cmin co cE cF cmin co caddc co wph cA cE
      cB cF rmbljoin.1 rmbljoin.5 rmbljoin.2 rmbljoin.6 addsub4d eqcomd wph cC
      cD cmin co cG cC cmin co caddc co cG cD cmin co ci cmul wph cC cD cG
      rmbljoin.3 rmbljoin.4 rmbljoin.7 npncan3d oveq2d oveq12d eqtrd $.
  $( Vertical juxtaposition cancels the common horizontal edge. $)
  rmbljoinv $p |- ( ph -> ( ( ( A - B ) + ( _i x. ( C - D ) ) ) + ( ( B - E )
    + ( _i x. ( F - G ) ) ) ) = ( ( A - E ) + ( _i x. ( ( C + F ) - ( D + G )
    ) ) ) ) $=
    wph cA cB cmin co ci cC cD cmin co cmul co caddc co cB cE cmin co ci cF cG
      cmin co cmul co caddc co caddc co cA cB cmin co cB cE cmin co caddc co
      ci cC cD cmin co cF cG cmin co caddc co cmul co caddc co cA cE cmin co
      ci cC cF caddc co cD cG caddc co cmin co cmul co caddc co wph cA cB cC
      cD cB cE cF cG rmbljoin.1 rmbljoin.2 rmbljoin.3 rmbljoin.4 rmbljoin.2
      rmbljoin.5 rmbljoin.6 rmbljoin.7 rmblorsum wph cA cB cmin co cB cE cmin
      co caddc co cA cE cmin co ci cC cD cmin co cF cG cmin co caddc co cmul
      co ci cC cF caddc co cD cG caddc co cmin co cmul co caddc wph cA cB cE
      rmbljoin.1 rmbljoin.2 rmbljoin.5 npncand wph cC cD cmin co cF cG cmin co
      caddc co cC cF caddc co cD cG caddc co cmin co ci cmul wph cC cF caddc
      co cD cG caddc co cmin co cC cD cmin co cF cG cmin co caddc co wph cC cF
      cD cG rmbljoin.3 rmbljoin.6 rmbljoin.4 rmbljoin.7 addsub4d eqcomd oveq2d
      oveq12d eqtrd $.
$}

${
  rmblquad.1 $e |- ( ph -> A e. CC ) $.
  rmblquad.2 $e |- ( ph -> B e. CC ) $.
  rmblquad.3 $e |- ( ph -> C e. CC ) $.
  rmblquad.4 $e |- ( ph -> D e. CC ) $.
  rmblquad.5 $e |- ( ph -> E e. CC ) $.
  rmblquad.6 $e |- ( ph -> F e. CC ) $.
  rmblquad.7 $e |- ( ph -> G e. CC ) $.
  rmblquad.8 $e |- ( ph -> H e. CC ) $.
  rmblquad.9 $e |- ( ph -> I e. CC ) $.
  rmblquad.10 $e |- ( ph -> J e. CC ) $.
  rmblquad.11 $e |- ( ph -> K e. CC ) $.
  rmblquad.12 $e |- ( ph -> L e. CC ) $.
  $( The sum of four oriented boundaries is the outer boundary. Both pairs of
    internal edges cancel. $)
  rmblquad $p |- ( ph -> ( ( ( ( A - C ) + ( _i x. ( I - G ) ) ) + ( ( B - D )
    + ( _i x. ( K - I ) ) ) ) + ( ( ( C - E ) + ( _i x. ( J - H ) ) ) + ( ( D
    - F ) + ( _i x. ( L - J ) ) ) ) ) = ( ( ( A + B ) - ( E + F ) ) + ( _i x.
    ( ( K + L ) - ( G + H ) ) ) ) ) $=
    wph cA cC cmin co ci cI cG cmin co cmul co caddc co cB cD cmin co ci cK cI
      cmin co cmul co caddc co caddc co cC cE cmin co ci cJ cH cmin co cmul co
      caddc co cD cF cmin co ci cL cJ cmin co cmul co caddc co caddc co caddc
      co cA cB caddc co cC cD caddc co cmin co ci cK cG cmin co cmul co caddc
      co cC cD caddc co cE cF caddc co cmin co ci cL cH cmin co cmul co caddc
      co caddc co cA cB caddc co cE cF caddc co cmin co ci cK cL caddc co cG
      cH caddc co cmin co cmul co caddc co wph cA cC cmin co ci cI cG cmin co
      cmul co caddc co cB cD cmin co ci cK cI cmin co cmul co caddc co caddc
      co cA cB caddc co cC cD caddc co cmin co ci cK cG cmin co cmul co caddc
      co cC cE cmin co ci cJ cH cmin co cmul co caddc co cD cF cmin co ci cL
      cJ cmin co cmul co caddc co caddc co cC cD caddc co cE cF caddc co cmin
      co ci cL cH cmin co cmul co caddc co caddc wph cA cC cI cG cB cD cK
      rmblquad.1 rmblquad.3 rmblquad.9 rmblquad.7 rmblquad.2 rmblquad.4
      rmblquad.11 rmbljoinh wph cC cE cJ cH cD cF cL rmblquad.3 rmblquad.5
      rmblquad.10 rmblquad.8 rmblquad.4 rmblquad.6 rmblquad.12 rmbljoinh
      oveq12d wph cA cB caddc co cC cD caddc co cK cG cE cF caddc co cL cH wph
      cA cB rmblquad.1 rmblquad.2 addcld wph cC cD rmblquad.3 rmblquad.4
      addcld rmblquad.11 rmblquad.7 wph cE cF rmblquad.5 rmblquad.6 addcld
      rmblquad.12 rmblquad.8 rmbljoinv eqtrd $.
$}

${
  rmblarea.1 $e |- ( ph -> R e. CC ) $.
  $( Doubling a side multiplies its squared side length by four. $)
  rmblarea $p |- ( ph -> ( ( R + R ) ^ 2 ) = ( ( ( R ^ 2 ) + ( R ^ 2 ) ) + ( (
    R ^ 2 ) + ( R ^ 2 ) ) ) ) $=
    wph cR cR caddc co c2 cexp co cR cR cmul co cR cR cmul co caddc co cR cR
      cmul co cR cR cmul co caddc co caddc co cR c2 cexp co cR c2 cexp co
      caddc co cR c2 cexp co cR c2 cexp co caddc co caddc co wph cR cR caddc
      co c2 cexp co cR cR caddc co cR cR caddc co cmul co cR cR cmul co cR cR
      cmul co caddc co cR cR cmul co cR cR cmul co caddc co caddc co wph cR cR
      caddc co wph cR cR rmblarea.1 rmblarea.1 addcld sqvald wph cR cR cR cR
      rmblarea.1 rmblarea.1 rmblarea.1 rmblarea.1 muladdd eqtrd wph cR c2 cexp
      co cR c2 cexp co caddc co cR cR cmul co cR cR cmul co caddc co cR c2
      cexp co cR c2 cexp co caddc co cR cR cmul co cR cR cmul co caddc co
      caddc wph cR c2 cexp co cR cR cmul co cR c2 cexp co cR cR cmul co caddc
      wph cR rmblarea.1 sqvald wph cR rmblarea.1 sqvald oveq12d wph cR c2 cexp
      co cR cR cmul co cR c2 cexp co cR cR cmul co caddc wph cR rmblarea.1
      sqvald wph cR rmblarea.1 sqvald oveq12d oveq12d eqtr4d $.
$}

${
  rmblfrac.1 $e |- ( ph -> R e. RR+ ) $.
  rmblfrac.2 $e |- ( ph -> T e. RR+ ) $.
  $( The coefficient times the area is the sum of the same bounds for the four
    equal children. $)
  rmblfrac $p |- ( ph -> ( T x. ( R ^ 2 ) ) = ( ( ( T x. ( ( R / 2 ) ^ 2 ) ) +
    ( T x. ( ( R / 2 ) ^ 2 ) ) ) + ( ( T x. ( ( R / 2 ) ^ 2 ) ) + ( T x. ( ( R
    / 2 ) ^ 2 ) ) ) ) ) $=
    wph cT cR c2 cexp co cmul co cT cR c2 cdiv co c2 cexp co cR c2 cdiv co c2
      cexp co caddc co cR c2 cdiv co c2 cexp co cR c2 cdiv co c2 cexp co caddc
      co caddc co cmul co cT cR c2 cdiv co c2 cexp co cmul co cT cR c2 cdiv co
      c2 cexp co cmul co caddc co cT cR c2 cdiv co c2 cexp co cmul co cT cR c2
      cdiv co c2 cexp co cmul co caddc co caddc co wph cR c2 cexp co cR c2
      cdiv co c2 cexp co cR c2 cdiv co c2 cexp co caddc co cR c2 cdiv co c2
      cexp co cR c2 cdiv co c2 cexp co caddc co caddc co cT cmul wph cR c2
      cdiv co cR c2 cdiv co caddc co c2 cexp co cR c2 cexp co cR c2 cdiv co c2
      cexp co cR c2 cdiv co c2 cexp co caddc co cR c2 cdiv co c2 cexp co cR c2
      cdiv co c2 cexp co caddc co caddc co wph cR c2 cdiv co cR c2 cdiv co
      caddc co cR c2 cexp wph cR wph cR rmblfrac.1 rpcnd 2halvesd oveq1d wph
      cR c2 cdiv co wph cR c2 wph cR rmblfrac.1 rpcnd c2 cc wcel wph 2cn a1i
      c2 cc0 wne wph 2ne0 a1i divcld rmblarea eqtr3d oveq2d wph cT cR c2 cdiv
      co c2 cexp co cR c2 cdiv co c2 cexp co caddc co cR c2 cdiv co c2 cexp co
      cR c2 cdiv co c2 cexp co caddc co caddc co cmul co cT cR c2 cdiv co c2
      cexp co cR c2 cdiv co c2 cexp co caddc co cmul co cT cR c2 cdiv co c2
      cexp co cR c2 cdiv co c2 cexp co caddc co cmul co caddc co cT cR c2 cdiv
      co c2 cexp co cmul co cT cR c2 cdiv co c2 cexp co cmul co caddc co cT cR
      c2 cdiv co c2 cexp co cmul co cT cR c2 cdiv co c2 cexp co cmul co caddc
      co caddc co wph cT cR c2 cdiv co c2 cexp co cR c2 cdiv co c2 cexp co
      caddc co cR c2 cdiv co c2 cexp co cR c2 cdiv co c2 cexp co caddc co wph
      cT rmblfrac.2 rpcnd wph cR c2 cdiv co c2 cexp co cR c2 cdiv co c2 cexp
      co wph cR c2 cdiv co wph cR c2 wph cR rmblfrac.1 rpcnd c2 cc wcel wph
      2cn a1i c2 cc0 wne wph 2ne0 a1i divcld sqcld wph cR c2 cdiv co wph cR c2
      wph cR rmblfrac.1 rpcnd c2 cc wcel wph 2cn a1i c2 cc0 wne wph 2ne0 a1i
      divcld sqcld addcld wph cR c2 cdiv co c2 cexp co cR c2 cdiv co c2 cexp
      co wph cR c2 cdiv co wph cR c2 wph cR rmblfrac.1 rpcnd c2 cc wcel wph
      2cn a1i c2 cc0 wne wph 2ne0 a1i divcld sqcld wph cR c2 cdiv co wph cR c2
      wph cR rmblfrac.1 rpcnd c2 cc wcel wph 2cn a1i c2 cc0 wne wph 2ne0 a1i
      divcld sqcld addcld adddid wph cT cR c2 cdiv co c2 cexp co cR c2 cdiv co
      c2 cexp co caddc co cmul co cT cR c2 cdiv co c2 cexp co cmul co cT cR c2
      cdiv co c2 cexp co cmul co caddc co cT cR c2 cdiv co c2 cexp co cR c2
      cdiv co c2 cexp co caddc co cmul co cT cR c2 cdiv co c2 cexp co cmul co
      cT cR c2 cdiv co c2 cexp co cmul co caddc co caddc wph cT cR c2 cdiv co
      c2 cexp co cR c2 cdiv co c2 cexp co wph cT rmblfrac.2 rpcnd wph cR c2
      cdiv co wph cR c2 wph cR rmblfrac.1 rpcnd c2 cc wcel wph 2cn a1i c2 cc0
      wne wph 2ne0 a1i divcld sqcld wph cR c2 cdiv co wph cR c2 wph cR
      rmblfrac.1 rpcnd c2 cc wcel wph 2cn a1i c2 cc0 wne wph 2ne0 a1i divcld
      sqcld adddid wph cT cR c2 cdiv co c2 cexp co cR c2 cdiv co c2 cexp co
      wph cT rmblfrac.2 rpcnd wph cR c2 cdiv co wph cR c2 wph cR rmblfrac.1
      rpcnd c2 cc wcel wph 2cn a1i c2 cc0 wne wph 2ne0 a1i divcld sqcld wph cR
      c2 cdiv co wph cR c2 wph cR rmblfrac.1 rpcnd c2 cc wcel wph 2cn a1i c2
      cc0 wne wph 2ne0 a1i divcld sqcld adddid oveq12d eqtrd eqtrd $.
$}

${
  rmblsumle.1 $e |- ( ph -> A e. CC ) $.
  rmblsumle.2 $e |- ( ph -> B e. CC ) $.
  rmblsumle.3 $e |- ( ph -> T e. RR ) $.
  rmblsumle.4 $e |- ( ph -> ( abs ` A ) <_ T ) $.
  rmblsumle.5 $e |- ( ph -> ( abs ` B ) <_ T ) $.
  $( The triangle inequality adds two equal error bounds. $)
  rmblsumle $p |- ( ph -> ( abs ` ( A + B ) ) <_ ( T + T ) ) $=
    wph cA cB caddc co cabs cfv cA cabs cfv cB cabs cfv caddc co cT cT caddc
      co wph cA cB caddc co wph cA cB rmblsumle.1 rmblsumle.2 addcld abscld
      wph cA cabs cfv cB cabs cfv wph cA rmblsumle.1 abscld wph cB rmblsumle.2
      abscld readdcld wph cT cT rmblsumle.3 rmblsumle.3 readdcld wph cA cB
      rmblsumle.1 rmblsumle.2 abstrid wph cA cabs cfv cB cabs cfv cT cT wph cA
      rmblsumle.1 abscld wph cB rmblsumle.2 abscld rmblsumle.3 rmblsumle.3
      rmblsumle.4 rmblsumle.5 le2addd letrd $.
$}

${
  rmblfour.1 $e |- ( ph -> A e. CC ) $.
  rmblfour.2 $e |- ( ph -> B e. CC ) $.
  rmblfour.3 $e |- ( ph -> C e. CC ) $.
  rmblfour.4 $e |- ( ph -> D e. CC ) $.
  rmblfour.5 $e |- ( ph -> R e. RR+ ) $.
  rmblfour.6 $e |- ( ph -> T e. RR+ ) $.
  rmblfour.7 $e |- ( ph -> ( abs ` A ) <_ ( T x. ( ( R / 2 ) ^ 2 ) ) ) $.
  rmblfour.8 $e |- ( ph -> ( abs ` B ) <_ ( T x. ( ( R / 2 ) ^ 2 ) ) ) $.
  rmblfour.9 $e |- ( ph -> ( abs ` C ) <_ ( T x. ( ( R / 2 ) ^ 2 ) ) ) $.
  rmblfour.10 $e |- ( ph -> ( abs ` D ) <_ ( T x. ( ( R / 2 ) ^ 2 ) ) ) $.
  $( A sum of four terms, each bounded in modulus by the coefficient times one
    quarter of the area, obeys the full area estimate. $)
  rmblfour $p |- ( ph -> ( abs ` ( ( A + B ) + ( C + D ) ) ) <_ ( T x. ( R ^ 2
    ) ) ) $=
    wph cA cB caddc co cC cD caddc co caddc co cabs cfv cT cR c2 cexp co cmul
      co cle wbr cA cB caddc co cC cD caddc co caddc co cabs cfv cT cR c2 cdiv
      co c2 cexp co cmul co cT cR c2 cdiv co c2 cexp co cmul co caddc co cT cR
      c2 cdiv co c2 cexp co cmul co cT cR c2 cdiv co c2 cexp co cmul co caddc
      co caddc co cle wbr wph cA cB caddc co cC cD caddc co cT cR c2 cdiv co
      c2 cexp co cmul co cT cR c2 cdiv co c2 cexp co cmul co caddc co wph cA
      cB rmblfour.1 rmblfour.2 addcld wph cC cD rmblfour.3 rmblfour.4 addcld
      wph cT cR c2 cdiv co c2 cexp co cmul co cT cR c2 cdiv co c2 cexp co cmul
      co wph cT cR c2 cdiv co c2 cexp co wph cT rmblfour.6 rpred wph cR c2
      cdiv co wph cR c2 cdiv co wph cR c2 rmblfour.5 c2 crp wcel wph 2rp a1i
      rpdivcld rpred resqcld remulcld wph cT cR c2 cdiv co c2 cexp co wph cT
      rmblfour.6 rpred wph cR c2 cdiv co wph cR c2 cdiv co wph cR c2
      rmblfour.5 c2 crp wcel wph 2rp a1i rpdivcld rpred resqcld remulcld
      readdcld wph cA cB cT cR c2 cdiv co c2 cexp co cmul co rmblfour.1
      rmblfour.2 wph cT cR c2 cdiv co c2 cexp co wph cT rmblfour.6 rpred wph
      cR c2 cdiv co wph cR c2 cdiv co wph cR c2 rmblfour.5 c2 crp wcel wph 2rp
      a1i rpdivcld rpred resqcld remulcld rmblfour.7 rmblfour.8 rmblsumle wph
      cC cD cT cR c2 cdiv co c2 cexp co cmul co rmblfour.3 rmblfour.4 wph cT
      cR c2 cdiv co c2 cexp co wph cT rmblfour.6 rpred wph cR c2 cdiv co wph
      cR c2 cdiv co wph cR c2 rmblfour.5 c2 crp wcel wph 2rp a1i rpdivcld
      rpred resqcld remulcld rmblfour.9 rmblfour.10 rmblsumle rmblsumle wph cT
      cR c2 cexp co cmul co cT cR c2 cdiv co c2 cexp co cmul co cT cR c2 cdiv
      co c2 cexp co cmul co caddc co cT cR c2 cdiv co c2 cexp co cmul co cT cR
      c2 cdiv co c2 cexp co cmul co caddc co caddc co cA cB caddc co cC cD
      caddc co caddc co cabs cfv cle wph cR cT rmblfour.5 rmblfour.6 rmblfrac
      breq2d mpbird $.
$}

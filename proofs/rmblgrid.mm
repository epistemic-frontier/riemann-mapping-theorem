${
  rmblrow.1 $e |- ( ph -> A e. CC ) $.
  rmblrow.2 $e |- ( ph -> B e. CC ) $.
  rmblrow.3 $e |- ( ph -> C e. CC ) $.
  rmblrow.4 $e |- ( ph -> D e. CC ) $.
  rmblrow.5 $e |- ( ph -> E e. CC ) $.
  rmblrow.6 $e |- ( ph -> F e. CC ) $.
  rmblrow.7 $e |- ( ph -> G e. CC ) $.
  rmblrow.8 $e |- ( ph -> H e. CC ) $.
  rmblrow.9 $e |- ( ph -> I e. CC ) $.
  rmblrow.10 $e |- ( ph -> J e. CC ) $.
  $( Cancel both internal vertical edges of a row of three squares. $)
  rmblrow $p |- ( ph -> ( ( ( ( A - D ) + ( _i x. ( H - G ) ) ) + ( ( B - E )
    + ( _i x. ( I - H ) ) ) ) + ( ( C - F ) + ( _i x. ( J - I ) ) ) ) = ( ( (
    ( A + B ) + C ) - ( ( D + E ) + F ) ) + ( _i x. ( J - G ) ) ) ) $=
    wph cA cD cmin co ci cH cG cmin co cmul co caddc co cB cE cmin co ci cI cH
      cmin co cmul co caddc co caddc co cC cF cmin co ci cJ cI cmin co cmul co
      caddc co caddc co cA cB caddc co cD cE caddc co cmin co ci cI cG cmin co
      cmul co caddc co cC cF cmin co ci cJ cI cmin co cmul co caddc co caddc
      co cA cB caddc co cC caddc co cD cE caddc co cF caddc co cmin co ci cJ
      cG cmin co cmul co caddc co wph cA cD cmin co ci cH cG cmin co cmul co
      caddc co cB cE cmin co ci cI cH cmin co cmul co caddc co caddc co cA cB
      caddc co cD cE caddc co cmin co ci cI cG cmin co cmul co caddc co cC cF
      cmin co ci cJ cI cmin co cmul co caddc co caddc wph cA cD cH cG cB cE cI
      rmblrow.1 rmblrow.4 rmblrow.8 rmblrow.7 rmblrow.2 rmblrow.5 rmblrow.9
      rmbljoinh oveq1d wph cA cB caddc co cD cE caddc co cI cG cC cF cJ wph cA
      cB rmblrow.1 rmblrow.2 addcld wph cD cE rmblrow.4 rmblrow.5 addcld
      rmblrow.9 rmblrow.7 rmblrow.3 rmblrow.6 rmblrow.10 rmbljoinh eqtrd $.
  $( Cancel both internal horizontal edges of a column of three rectangles. $)
  rmblcol $p |- ( ph -> ( ( ( ( A - B ) + ( _i x. ( E - H ) ) ) + ( ( B - C )
    + ( _i x. ( F - I ) ) ) ) + ( ( C - D ) + ( _i x. ( G - J ) ) ) ) = ( ( A
    - D ) + ( _i x. ( ( ( E + F ) + G ) - ( ( H + I ) + J ) ) ) ) ) $=
    wph cA cB cmin co ci cE cH cmin co cmul co caddc co cB cC cmin co ci cF cI
      cmin co cmul co caddc co caddc co cC cD cmin co ci cG cJ cmin co cmul co
      caddc co caddc co cA cC cmin co ci cE cF caddc co cH cI caddc co cmin co
      cmul co caddc co cC cD cmin co ci cG cJ cmin co cmul co caddc co caddc
      co cA cD cmin co ci cE cF caddc co cG caddc co cH cI caddc co cJ caddc
      co cmin co cmul co caddc co wph cA cB cmin co ci cE cH cmin co cmul co
      caddc co cB cC cmin co ci cF cI cmin co cmul co caddc co caddc co cA cC
      cmin co ci cE cF caddc co cH cI caddc co cmin co cmul co caddc co cC cD
      cmin co ci cG cJ cmin co cmul co caddc co caddc wph cA cB cE cH cC cF cI
      rmblrow.1 rmblrow.2 rmblrow.5 rmblrow.8 rmblrow.3 rmblrow.6 rmblrow.9
      rmbljoinv oveq1d wph cA cC cE cF caddc co cH cI caddc co cD cG cJ
      rmblrow.1 rmblrow.3 wph cE cF rmblrow.5 rmblrow.6 addcld wph cH cI
      rmblrow.8 rmblrow.9 addcld rmblrow.4 rmblrow.7 rmblrow.10 rmbljoinv
      eqtrd $.
$}

${
  rmblgrid.1 $e |- ( ph -> A e. CC ) $.
  rmblgrid.2 $e |- ( ph -> B e. CC ) $.
  rmblgrid.3 $e |- ( ph -> C e. CC ) $.
  rmblgrid.4 $e |- ( ph -> D e. CC ) $.
  rmblgrid.5 $e |- ( ph -> E e. CC ) $.
  rmblgrid.6 $e |- ( ph -> F e. CC ) $.
  rmblgrid.7 $e |- ( ph -> G e. CC ) $.
  rmblgrid.8 $e |- ( ph -> H e. CC ) $.
  rmblgrid.9 $e |- ( ph -> I e. CC ) $.
  rmblgrid.10 $e |- ( ph -> J e. CC ) $.
  rmblgrid.11 $e |- ( ph -> K e. CC ) $.
  rmblgrid.12 $e |- ( ph -> L e. CC ) $.
  rmblgrid.13 $e |- ( ph -> M e. CC ) $.
  rmblgrid.14 $e |- ( ph -> N e. CC ) $.
  rmblgrid.15 $e |- ( ph -> O e. CC ) $.
  rmblgrid.16 $e |- ( ph -> P e. CC ) $.
  rmblgrid.17 $e |- ( ph -> Q e. CC ) $.
  rmblgrid.18 $e |- ( ph -> R e. CC ) $.
  rmblgrid.19 $e |- ( ph -> S e. CC ) $.
  rmblgrid.20 $e |- ( ph -> T e. CC ) $.
  rmblgrid.21 $e |- ( ph -> U e. CC ) $.
  rmblgrid.22 $e |- ( ph -> V e. CC ) $.
  rmblgrid.23 $e |- ( ph -> W e. CC ) $.
  rmblgrid.24 $e |- ( ph -> X e. CC ) $.
  $( Summing nine oriented boundaries leaves only the exterior edges. $)
  rmblgrid $p |- ( ph -> ( ( ( ( ( ( A - D ) + ( _i x. ( N - M ) ) ) + ( ( B -
    E ) + ( _i x. ( O - N ) ) ) ) + ( ( C - F ) + ( _i x. ( P - O ) ) ) ) + (
    ( ( ( D - G ) + ( _i x. ( R - Q ) ) ) + ( ( E - H ) + ( _i x. ( S - R ) )
    ) ) + ( ( F - I ) + ( _i x. ( T - S ) ) ) ) ) + ( ( ( ( G - J ) + ( _i x.
    ( V - U ) ) ) + ( ( H - K ) + ( _i x. ( W - V ) ) ) ) + ( ( I - L ) + ( _i
    x. ( X - W ) ) ) ) ) = ( ( ( ( A + B ) + C ) - ( ( J + K ) + L ) ) + ( _i
    x. ( ( ( P + T ) + X ) - ( ( M + Q ) + U ) ) ) ) ) $=
    wph cA cD cmin co ci cN cM cmin co cmul co caddc co cB cE cmin co ci cO cN
      cmin co cmul co caddc co caddc co cC cF cmin co ci cP cO cmin co cmul co
      caddc co caddc co cD cG cmin co ci cR cQ cmin co cmul co caddc co cE cH
      cmin co ci cS cR cmin co cmul co caddc co caddc co cF cI cmin co ci cT
      cS cmin co cmul co caddc co caddc co caddc co cG cJ cmin co ci cV cU
      cmin co cmul co caddc co cH cK cmin co ci cW cV cmin co cmul co caddc co
      caddc co cI cL cmin co ci cX cW cmin co cmul co caddc co caddc co caddc
      co cA cB caddc co cC caddc co cD cE caddc co cF caddc co cmin co ci cP
      cM cmin co cmul co caddc co cD cE caddc co cF caddc co cG cH caddc co cI
      caddc co cmin co ci cT cQ cmin co cmul co caddc co caddc co cG cH caddc
      co cI caddc co cJ cK caddc co cL caddc co cmin co ci cX cU cmin co cmul
      co caddc co caddc co cA cB caddc co cC caddc co cJ cK caddc co cL caddc
      co cmin co ci cP cT caddc co cX caddc co cM cQ caddc co cU caddc co cmin
      co cmul co caddc co wph cA cD cmin co ci cN cM cmin co cmul co caddc co
      cB cE cmin co ci cO cN cmin co cmul co caddc co caddc co cC cF cmin co
      ci cP cO cmin co cmul co caddc co caddc co cD cG cmin co ci cR cQ cmin
      co cmul co caddc co cE cH cmin co ci cS cR cmin co cmul co caddc co
      caddc co cF cI cmin co ci cT cS cmin co cmul co caddc co caddc co caddc
      co cA cB caddc co cC caddc co cD cE caddc co cF caddc co cmin co ci cP
      cM cmin co cmul co caddc co cD cE caddc co cF caddc co cG cH caddc co cI
      caddc co cmin co ci cT cQ cmin co cmul co caddc co caddc co cG cJ cmin
      co ci cV cU cmin co cmul co caddc co cH cK cmin co ci cW cV cmin co cmul
      co caddc co caddc co cI cL cmin co ci cX cW cmin co cmul co caddc co
      caddc co cG cH caddc co cI caddc co cJ cK caddc co cL caddc co cmin co
      ci cX cU cmin co cmul co caddc co caddc wph cA cD cmin co ci cN cM cmin
      co cmul co caddc co cB cE cmin co ci cO cN cmin co cmul co caddc co
      caddc co cC cF cmin co ci cP cO cmin co cmul co caddc co caddc co cA cB
      caddc co cC caddc co cD cE caddc co cF caddc co cmin co ci cP cM cmin co
      cmul co caddc co cD cG cmin co ci cR cQ cmin co cmul co caddc co cE cH
      cmin co ci cS cR cmin co cmul co caddc co caddc co cF cI cmin co ci cT
      cS cmin co cmul co caddc co caddc co cD cE caddc co cF caddc co cG cH
      caddc co cI caddc co cmin co ci cT cQ cmin co cmul co caddc co caddc wph
      cA cB cC cD cE cF cM cN cO cP rmblgrid.1 rmblgrid.2 rmblgrid.3
      rmblgrid.4 rmblgrid.5 rmblgrid.6 rmblgrid.13 rmblgrid.14 rmblgrid.15
      rmblgrid.16 rmblrow wph cD cE cF cG cH cI cQ cR cS cT rmblgrid.4
      rmblgrid.5 rmblgrid.6 rmblgrid.7 rmblgrid.8 rmblgrid.9 rmblgrid.17
      rmblgrid.18 rmblgrid.19 rmblgrid.20 rmblrow oveq12d wph cG cH cI cJ cK
      cL cU cV cW cX rmblgrid.7 rmblgrid.8 rmblgrid.9 rmblgrid.10 rmblgrid.11
      rmblgrid.12 rmblgrid.21 rmblgrid.22 rmblgrid.23 rmblgrid.24 rmblrow
      oveq12d wph cA cB caddc co cC caddc co cD cE caddc co cF caddc co cG cH
      caddc co cI caddc co cJ cK caddc co cL caddc co cP cT cX cM cQ cU wph cA
      cB caddc co cC wph cA cB rmblgrid.1 rmblgrid.2 addcld rmblgrid.3 addcld
      wph cD cE caddc co cF wph cD cE rmblgrid.4 rmblgrid.5 addcld rmblgrid.6
      addcld wph cG cH caddc co cI wph cG cH rmblgrid.7 rmblgrid.8 addcld
      rmblgrid.9 addcld wph cJ cK caddc co cL wph cJ cK rmblgrid.10
      rmblgrid.11 addcld rmblgrid.12 addcld rmblgrid.16 rmblgrid.20
      rmblgrid.24 rmblgrid.13 rmblgrid.17 rmblgrid.21 rmblcol eqtrd $.
  rmblhole.1 $e |- ( ph -> ( ( A - D ) + ( _i x. ( N - M ) ) ) = 0 ) $.
  rmblhole.2 $e |- ( ph -> ( ( B - E ) + ( _i x. ( O - N ) ) ) = 0 ) $.
  rmblhole.3 $e |- ( ph -> ( ( C - F ) + ( _i x. ( P - O ) ) ) = 0 ) $.
  rmblhole.4 $e |- ( ph -> ( ( D - G ) + ( _i x. ( R - Q ) ) ) = 0 ) $.
  rmblhole.5 $e |- ( ph -> ( ( F - I ) + ( _i x. ( T - S ) ) ) = 0 ) $.
  rmblhole.6 $e |- ( ph -> ( ( G - J ) + ( _i x. ( V - U ) ) ) = 0 ) $.
  rmblhole.7 $e |- ( ph -> ( ( H - K ) + ( _i x. ( W - V ) ) ) = 0 ) $.
  rmblhole.8 $e |- ( ph -> ( ( I - L ) + ( _i x. ( X - W ) ) ) = 0 ) $.
  $( If the eight outer cells have zero integral, the exterior boundary
    integral equals that of the central cell. $)
  rmblhole $p |- ( ph -> ( ( ( ( A + B ) + C ) - ( ( J + K ) + L ) ) + ( _i x.
    ( ( ( P + T ) + X ) - ( ( M + Q ) + U ) ) ) ) = ( ( E - H ) + ( _i x. ( S
    - R ) ) ) ) $=
    wph cA cD cmin co ci cN cM cmin co cmul co caddc co cB cE cmin co ci cO cN
      cmin co cmul co caddc co caddc co cC cF cmin co ci cP cO cmin co cmul co
      caddc co caddc co cD cG cmin co ci cR cQ cmin co cmul co caddc co cE cH
      cmin co ci cS cR cmin co cmul co caddc co caddc co cF cI cmin co ci cT
      cS cmin co cmul co caddc co caddc co caddc co cG cJ cmin co ci cV cU
      cmin co cmul co caddc co cH cK cmin co ci cW cV cmin co cmul co caddc co
      caddc co cI cL cmin co ci cX cW cmin co cmul co caddc co caddc co caddc
      co cA cB caddc co cC caddc co cJ cK caddc co cL caddc co cmin co ci cP
      cT caddc co cX caddc co cM cQ caddc co cU caddc co cmin co cmul co caddc
      co cE cH cmin co ci cS cR cmin co cmul co caddc co wph cA cB cC cD cP cQ
      cR cS cT cU cE cF cG cH cI cJ cK cL cM cN cO cV cW cX rmblgrid.1
      rmblgrid.2 rmblgrid.3 rmblgrid.4 rmblgrid.5 rmblgrid.6 rmblgrid.7
      rmblgrid.8 rmblgrid.9 rmblgrid.10 rmblgrid.11 rmblgrid.12 rmblgrid.13
      rmblgrid.14 rmblgrid.15 rmblgrid.16 rmblgrid.17 rmblgrid.18 rmblgrid.19
      rmblgrid.20 rmblgrid.21 rmblgrid.22 rmblgrid.23 rmblgrid.24 rmblgrid wph
      cA cD cmin co ci cN cM cmin co cmul co caddc co cB cE cmin co ci cO cN
      cmin co cmul co caddc co caddc co cC cF cmin co ci cP cO cmin co cmul co
      caddc co caddc co cD cG cmin co ci cR cQ cmin co cmul co caddc co cE cH
      cmin co ci cS cR cmin co cmul co caddc co caddc co cF cI cmin co ci cT
      cS cmin co cmul co caddc co caddc co caddc co cG cJ cmin co ci cV cU
      cmin co cmul co caddc co cH cK cmin co ci cW cV cmin co cmul co caddc co
      caddc co cI cL cmin co ci cX cW cmin co cmul co caddc co caddc co caddc
      co cc0 cE cH cmin co ci cS cR cmin co cmul co caddc co caddc co cc0
      caddc co cE cH cmin co ci cS cR cmin co cmul co caddc co wph cA cD cmin
      co ci cN cM cmin co cmul co caddc co cB cE cmin co ci cO cN cmin co cmul
      co caddc co caddc co cC cF cmin co ci cP cO cmin co cmul co caddc co
      caddc co cD cG cmin co ci cR cQ cmin co cmul co caddc co cE cH cmin co
      ci cS cR cmin co cmul co caddc co caddc co cF cI cmin co ci cT cS cmin
      co cmul co caddc co caddc co caddc co cc0 cE cH cmin co ci cS cR cmin co
      cmul co caddc co caddc co cG cJ cmin co ci cV cU cmin co cmul co caddc
      co cH cK cmin co ci cW cV cmin co cmul co caddc co caddc co cI cL cmin
      co ci cX cW cmin co cmul co caddc co caddc co cc0 caddc wph cA cD cmin
      co ci cN cM cmin co cmul co caddc co cB cE cmin co ci cO cN cmin co cmul
      co caddc co caddc co cC cF cmin co ci cP cO cmin co cmul co caddc co
      caddc co cc0 cD cG cmin co ci cR cQ cmin co cmul co caddc co cE cH cmin
      co ci cS cR cmin co cmul co caddc co caddc co cF cI cmin co ci cT cS
      cmin co cmul co caddc co caddc co cE cH cmin co ci cS cR cmin co cmul co
      caddc co caddc wph cA cD cmin co ci cN cM cmin co cmul co caddc co cB cE
      cmin co ci cO cN cmin co cmul co caddc co caddc co cC cF cmin co ci cP
      cO cmin co cmul co caddc co caddc co cc0 cc0 caddc co cc0 caddc co cc0
      wph cA cD cmin co ci cN cM cmin co cmul co caddc co cB cE cmin co ci cO
      cN cmin co cmul co caddc co caddc co cc0 cc0 caddc co cC cF cmin co ci
      cP cO cmin co cmul co caddc co cc0 caddc wph cA cD cmin co ci cN cM cmin
      co cmul co caddc co cc0 cB cE cmin co ci cO cN cmin co cmul co caddc co
      cc0 caddc rmblhole.1 rmblhole.2 oveq12d rmblhole.3 oveq12d wph cc0 cc0
      caddc co cc0 caddc co cc0 cc0 caddc co cc0 wph cc0 cc0 caddc co cc0 cc0
      caddc wph cc0 cc0 cc wcel wph 0cn a1i addlidd oveq1d wph cc0 cc0 cc wcel
      wph 0cn a1i addridd eqtrd eqtrd wph cD cG cmin co ci cR cQ cmin co cmul
      co caddc co cE cH cmin co ci cS cR cmin co cmul co caddc co caddc co cF
      cI cmin co ci cT cS cmin co cmul co caddc co caddc co cc0 cE cH cmin co
      ci cS cR cmin co cmul co caddc co caddc co cc0 caddc co cE cH cmin co ci
      cS cR cmin co cmul co caddc co wph cD cG cmin co ci cR cQ cmin co cmul
      co caddc co cE cH cmin co ci cS cR cmin co cmul co caddc co caddc co cc0
      cE cH cmin co ci cS cR cmin co cmul co caddc co caddc co cF cI cmin co
      ci cT cS cmin co cmul co caddc co cc0 caddc wph cD cG cmin co ci cR cQ
      cmin co cmul co caddc co cc0 cE cH cmin co ci cS cR cmin co cmul co
      caddc co cE cH cmin co ci cS cR cmin co cmul co caddc co caddc
      rmblhole.4 wph cE cH cmin co ci cS cR cmin co cmul co caddc co eqidd
      oveq12d rmblhole.5 oveq12d wph cc0 cE cH cmin co ci cS cR cmin co cmul
      co caddc co caddc co cc0 caddc co cE cH cmin co ci cS cR cmin co cmul co
      caddc co cc0 caddc co cE cH cmin co ci cS cR cmin co cmul co caddc co
      wph cc0 cE cH cmin co ci cS cR cmin co cmul co caddc co caddc co cE cH
      cmin co ci cS cR cmin co cmul co caddc co cc0 caddc wph cE cH cmin co ci
      cS cR cmin co cmul co caddc co wph cE cH cS cR rmblgrid.5 rmblgrid.8
      rmblgrid.19 rmblgrid.18 rmblor addlidd oveq1d wph cE cH cmin co ci cS cR
      cmin co cmul co caddc co wph cE cH cS cR rmblgrid.5 rmblgrid.8
      rmblgrid.19 rmblgrid.18 rmblor addridd eqtrd eqtrd oveq12d wph cG cJ
      cmin co ci cV cU cmin co cmul co caddc co cH cK cmin co ci cW cV cmin co
      cmul co caddc co caddc co cI cL cmin co ci cX cW cmin co cmul co caddc
      co caddc co cc0 cc0 caddc co cc0 caddc co cc0 wph cG cJ cmin co ci cV cU
      cmin co cmul co caddc co cH cK cmin co ci cW cV cmin co cmul co caddc co
      caddc co cc0 cc0 caddc co cI cL cmin co ci cX cW cmin co cmul co caddc
      co cc0 caddc wph cG cJ cmin co ci cV cU cmin co cmul co caddc co cc0 cH
      cK cmin co ci cW cV cmin co cmul co caddc co cc0 caddc rmblhole.6
      rmblhole.7 oveq12d rmblhole.8 oveq12d wph cc0 cc0 caddc co cc0 caddc co
      cc0 cc0 caddc co cc0 wph cc0 cc0 caddc co cc0 cc0 caddc wph cc0 cc0 cc
      wcel wph 0cn a1i addlidd oveq1d wph cc0 cc0 cc wcel wph 0cn a1i addridd
      eqtrd eqtrd oveq12d wph cc0 cE cH cmin co ci cS cR cmin co cmul co caddc
      co caddc co cc0 caddc co cE cH cmin co ci cS cR cmin co cmul co caddc co
      cc0 caddc co cE cH cmin co ci cS cR cmin co cmul co caddc co wph cc0 cE
      cH cmin co ci cS cR cmin co cmul co caddc co caddc co cE cH cmin co ci
      cS cR cmin co cmul co caddc co cc0 caddc wph cE cH cmin co ci cS cR cmin
      co cmul co caddc co wph cE cH cS cR rmblgrid.5 rmblgrid.8 rmblgrid.19
      rmblgrid.18 rmblor addlidd oveq1d wph cE cH cmin co ci cS cR cmin co
      cmul co caddc co wph cE cH cS cR rmblgrid.5 rmblgrid.8 rmblgrid.19
      rmblgrid.18 rmblor addridd eqtrd eqtrd eqtr3d $.
$}

${
  rmandvc.d $e |- ( ph -> ( CC _D F ) = ( S X. { C } ) ) $.
  rmandvc.c $e |- ( ph -> C e. CC ) $.
  $( A specified constant derivative on a set witnesses holomorphicity there.
    $)
  rmandvc $p |- ( ph -> S C_ dom ( CC _D F ) ) $=
    wph cS cS cc cF cdv co cdm cS ssid wph cc cF cdv co cdm cS cC csn cxp cdm
      cS wph cc cF cdv co cS cC csn cxp rmandvc.d dmeqd wph cC csn c0 wne cS
      cC csn cxp cdm cS wceq wph cC cc rmandvc.c snn0d cS cC csn dmxp syl
      eqtrd sseqtrrid $.
  rmandvc.x $e |- ( ph -> X e. S ) $.
  $( Value of a constant derivative. $)
  rmandvcv $p |- ( ph -> ( ( CC _D F ) ` X ) = C ) $=
    wph cX cc cF cdv co cfv cX cS cC csn cxp cfv cC wph cX cc cF cdv co cS cC
      csn cxp rmandvc.d fveq1d wph cC cc wcel cX cS wcel cX cS cC csn cxp cfv
      cC wceq rmandvc.c rmandvc.x cS cC cX cc fvconst2g syl2anc eqtrd $.
$}

${
  $d x ph $.
  $d x S $.
  $d x R $.
  $d x A $.
  rmanlin.s $e |- ( ph -> S e. ( TopOpen ` CCfld ) ) $.
  rmanlin.a $e |- ( ph -> A e. CC ) $.
  rmanlin.r $e |- ( ph -> R e. CC ) $.
  $( The derivative of the affine map on an open subset of the complex plane
    is its linear coefficient. $)
  rmanlind $p |- ( ph -> ( CC _D ( x e. S |-> ( A + ( R x. x ) ) ) ) = ( S X.
    { R } ) ) $=
    wph cc vx cS cA cR vx cv cmul co caddc co cmpt cdv co vx cS cR cmpt cS cR
      csn cxp wph cc vx cS cA cR vx cv cmul co caddc co cmpt cdv co vx cS cc0
      cR caddc co cmpt vx cS cR cmpt wph vx cA cc0 cR vx cv cmul co cR cc cc
      cc cS cc cr cc cpr wcel wph cnelprrecn a1i wph cA cc wcel vx cv cS wcel
      rmanlin.a adantr wph vx cv cS wcel wa 0cnd wph vx cS cA cc cc cr cc cpr
      wcel wph cnelprrecn a1i wph cS ccnfld ctopn cfv ccnfld ctopn cfv cc
      crest co rmanlin.s ccnfld ctopn cfv ctop wcel ccnfld ctopn cfv cc crest
      co ccnfld ctopn cfv wceq ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtop
      ccnfld ctopn cfv ctop cc unicntop restid ax-mp eleqtrrdi rmanlin.a
      dvmptconst wph vx cv cS wcel wa cR vx cv wph cR cc wcel vx cv cS wcel
      rmanlin.r adantr wph cS cc vx cv wph cS ccnfld ctopn cfv cuni cc wph cS
      ccnfld ctopn cfv wcel cS ccnfld ctopn cfv cuni wss rmanlin.s cS ccnfld
      ctopn cfv elssuni syl unicntop sseqtrrdi sselda mulcld wph cR cc wcel vx
      cv cS wcel rmanlin.r adantr wph cc vx cS cR vx cv cmul co cmpt cdv co vx
      cS cR c1 cmul co cmpt vx cS cR cmpt wph vx vx cv c1 cR cc cc cS cc cr cc
      cpr wcel wph cnelprrecn a1i wph cS cc vx cv wph cS ccnfld ctopn cfv cuni
      cc wph cS ccnfld ctopn cfv wcel cS ccnfld ctopn cfv cuni wss rmanlin.s
      cS ccnfld ctopn cfv elssuni syl unicntop sseqtrrdi sselda wph vx cv cS
      wcel wa 1cnd wph vx cS cc cc cr cc cpr wcel wph cnelprrecn a1i wph cS
      ccnfld ctopn cfv ccnfld ctopn cfv cc crest co rmanlin.s ccnfld ctopn cfv
      ctop wcel ccnfld ctopn cfv cc crest co ccnfld ctopn cfv wceq ccnfld
      ctopn cfv ccnfld ctopn cfv eqid cnfldtop ccnfld ctopn cfv ctop cc
      unicntop restid ax-mp eleqtrrdi dvmptidg rmanlin.r dvmptcmul wph vx cS
      cR c1 cmul co cR wph cR rmanlin.r mulridd mpteq2dv eqtrd dvmptadd wph vx
      cS cc0 cR caddc co cR wph cR rmanlin.r addlidd mpteq2dv eqtrd vx cS cR
      fconstmpt eqtr4di $.
  rmanlin.n $e |- ( ph -> R =/= 0 ) $.
  $( The derivative of translation followed by division by a nonzero complex
    constant. $)
  rmannormd $p |- ( ph -> ( CC _D ( x e. S |-> ( ( x - A ) / R ) ) ) = ( S X.
    { ( 1 / R ) } ) ) $=
    wph cc vx cS vx cv cA cmin co cR cdiv co cmpt cdv co vx cS c1 cR cdiv co
      cmpt cS c1 cR cdiv co csn cxp wph vx vx cv cA cmin co c1 cR cc cc cS cc
      cr cc cpr wcel wph cnelprrecn a1i wph vx cv cS wcel wa vx cv cA wph cS
      cc vx cv wph cS ccnfld ctopn cfv cuni cc wph cS ccnfld ctopn cfv wcel cS
      ccnfld ctopn cfv cuni wss rmanlin.s cS ccnfld ctopn cfv elssuni syl
      unicntop sseqtrrdi sselda wph cA cc wcel vx cv cS wcel rmanlin.a adantr
      subcld wph vx cv cS wcel wa 1cnd wph cc vx cS vx cv cA cmin co cmpt cdv
      co vx cS c1 cc0 cmin co cmpt vx cS c1 cmpt wph vx vx cv c1 cA cc0 cc cc
      cc cS cc cr cc cpr wcel wph cnelprrecn a1i wph cS cc vx cv wph cS ccnfld
      ctopn cfv cuni cc wph cS ccnfld ctopn cfv wcel cS ccnfld ctopn cfv cuni
      wss rmanlin.s cS ccnfld ctopn cfv elssuni syl unicntop sseqtrrdi sselda
      wph vx cv cS wcel wa 1cnd wph vx cS cc cc cr cc cpr wcel wph cnelprrecn
      a1i wph cS ccnfld ctopn cfv ccnfld ctopn cfv cc crest co rmanlin.s
      ccnfld ctopn cfv ctop wcel ccnfld ctopn cfv cc crest co ccnfld ctopn cfv
      wceq ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtop ccnfld ctopn cfv
      ctop cc unicntop restid ax-mp eleqtrrdi dvmptidg wph cA cc wcel vx cv cS
      wcel rmanlin.a adantr wph vx cv cS wcel wa 0cnd wph vx cS cA cc cc cr cc
      cpr wcel wph cnelprrecn a1i wph cS ccnfld ctopn cfv ccnfld ctopn cfv cc
      crest co rmanlin.s ccnfld ctopn cfv ctop wcel ccnfld ctopn cfv cc crest
      co ccnfld ctopn cfv wceq ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtop
      ccnfld ctopn cfv ctop cc unicntop restid ax-mp eleqtrrdi rmanlin.a
      dvmptconst dvmptsub wph vx cS c1 cc0 cmin co c1 wph c1 wph 1cnd subid1d
      mpteq2dv eqtrd rmanlin.r rmanlin.n dvmptdivc vx cS c1 cR cdiv co
      fconstmpt eqtr4di $.
$}

${
  rmanlinid.a $e |- ( ph -> A e. CC ) $.
  rmanlinid.r $e |- ( ph -> R e. CC ) $.
  rmanlinid.n $e |- ( ph -> R =/= 0 ) $.
  rmanlinid.x $e |- ( ph -> X e. CC ) $.
  $( The affine map is a left inverse of normalization. $)
  rmanlinid $p |- ( ph -> ( A + ( R x. ( ( X - A ) / R ) ) ) = X ) $=
    wph cA cR cX cA cmin co cR cdiv co cmul co caddc co cA cX cA cmin co caddc
      co cX wph cR cX cA cmin co cR cdiv co cmul co cX cA cmin co cA caddc wph
      cX cA cmin co cR wph cX cA rmanlinid.x rmanlinid.a subcld rmanlinid.r
      rmanlinid.n divcan2d oveq2d wph cA cX rmanlinid.a rmanlinid.x pncan3d
      eqtrd $.
  $( The affine map is also a right inverse. $)
  rmannormid $p |- ( ph -> ( ( ( A + ( R x. X ) ) - A ) / R ) = X ) $=
    wph cA cR cX cmul co caddc co cA cmin co cR cdiv co cR cX cmul co cR cdiv
      co cX wph cA cR cX cmul co caddc co cA cmin co cR cX cmul co cR cdiv wph
      cA cR cX cmul co rmanlinid.a wph cR cX rmanlinid.r rmanlinid.x mulcld
      pncan2d oveq1d wph cX cR rmanlinid.x rmanlinid.r rmanlinid.n divcan3d
      eqtrd $.
$}

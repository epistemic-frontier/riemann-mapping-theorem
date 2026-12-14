${
  rmanchain.1 $e |- ( ph -> F : A --> B ) $.
  rmanchain.2 $e |- ( ph -> G : B --> C ) $.
  rmanchain.3 $e |- ( ph -> A C_ dom ( CC _D F ) ) $.
  rmanchain.4 $e |- ( ph -> B C_ dom ( CC _D G ) ) $.
  rmanchain.5 $e |- ( ph -> Z e. A ) $.
  rmanchain.6 $e |- ( ph -> ( F ` Z ) = 0 ) $.
  $( The complex chain rule at a source point that the first map sends to
    zero. $)
  rmanchain $p |- ( ph -> ( ( CC _D ( G o. F ) ) ` Z ) = ( ( ( CC _D G ) ` 0 )
    x. ( ( CC _D F ) ` Z ) ) ) $=
    wph cZ cc cG cF ccom cdv co cfv cZ cF cfv cc cG cdv co cfv cZ cc cF cdv co
      cfv cmul co cc0 cc cG cdv co cfv cZ cc cF cdv co cfv cmul co wph cZ cc
      cc cG cF cB cA wph cB cC cG rmanchain.2 rmanchain.4 rmanf wph cB cG
      rmanchain.4 rmanss rmanchain.1 wph cA cF rmanchain.3 rmanss cc cr cc cpr
      wcel wph cnelprrecn a1i cc cr cc cpr wcel wph cnelprrecn a1i wph cB cc
      cG cdv co cdm cZ cF cfv rmanchain.4 wph cA cB cZ cF rmanchain.1
      rmanchain.5 ffvelcdmd sseldd wph cA cc cF cdv co cdm cZ rmanchain.3
      rmanchain.5 sseldd dvco wph cZ cF cfv cc cG cdv co cfv cc0 cc cG cdv co
      cfv cZ cc cF cdv co cfv cmul wph cZ cF cfv cc0 cc cG cdv co rmanchain.6
      fveq2d oveq1d eqtrd $.
$}

${
  rmanzero.1 $e |- ( ph -> F : A --> B ) $.
  rmanzero.2 $e |- ( ph -> Z e. A ) $.
  rmanzero.3 $e |- ( ph -> ( F ` Z ) = 0 ) $.
  rmanzero.4 $e |- ( ph -> ( G ` 0 ) = 0 ) $.
  $( Preservation of the chosen base point under composition. $)
  rmanzero $p |- ( ph -> ( ( G o. F ) ` Z ) = 0 ) $=
    wph cZ cG cF ccom cfv cZ cF cfv cG cfv cc0 cG cfv cc0 wph cA cB cF wf cZ
      cA wcel cZ cG cF ccom cfv cZ cF cfv cG cfv wceq rmanzero.1 rmanzero.2 cA
      cB cZ cG cF fvco3 syl2anc wph cZ cF cfv cc0 cG rmanzero.3 fveq2d
      rmanzero.4 3eqtrd $.
$}

${
  rmanstepl.1 $e |- ( ph -> F : A --> B ) $.
  rmanstepl.2 $e |- ( ph -> ( H o. Q ) = ( _I |` B ) ) $.
  rmanstepl.3 $e |- ( ph -> ( G o. F ) = ( _I |` A ) ) $.
  $( The forward and inverse updates preserve the left inverse identity.  Only
    the image restriction of the first map is needed. $)
  rmanstepl $p |- ( ph -> ( ( G o. H ) o. ( Q o. F ) ) = ( _I |` A ) ) $=
    wph cG cH ccom cQ cF ccom ccom cG cH cQ cF ccom ccom ccom cid cA cres cG
      cH cQ cF ccom coass wph cG cH cQ cF ccom ccom ccom cG cF ccom cid cA
      cres wph cH cQ cF ccom ccom cF cG wph cH cQ cF ccom ccom cH cQ ccom cF
      ccom cF cH cQ cF coass wph cH cQ ccom cF ccom cid cB cres cF ccom cF wph
      cH cQ ccom cid cB cres cF rmanstepl.2 coeq1d wph cA cB cF wf cid cB cres
      cF ccom cF wceq rmanstepl.1 cA cB cF fcoi2 syl eqtrd eqtr3id coeq2d
      rmanstepl.3 eqtrd eqtrid $.
$}

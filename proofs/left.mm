${
  rmlinj.1 $e |- ( ph -> F : A --> B ) $.
  rmlinj.2 $e |- ( ph -> G : B --> CC ) $.
  rmlinj.3 $e |- ( ph -> ( G o. F ) = ( _I |` A ) ) $.
  $( A candidate with a left inverse on the target is injective. $)
  rmlinj $p |- ( ph -> F : A -1-1-> B ) $=
    wph cA cB cF wf cG cF ccom cid cA cres wceq cA cB cF wf1 rmlinj.1 rmlinj.3
      cA cB cG cF fcof1 syl2anc $.
  rmlzero.1 $e |- ( ph -> 0 e. A ) $.
  rmlzero.2 $e |- ( ph -> ( F ` 0 ) = 0 ) $.
  $( If zero is fixed, the left inverse fixes zero too. $)
  rmlzero $p |- ( ph -> ( G ` 0 ) = 0 ) $=
    wph cc0 cG cF ccom cfv cc0 cG cfv cc0 wph cc0 cG cF ccom cfv cc0 cF cfv cG
      cfv cc0 cG cfv wph cA cB cF wf cc0 cA wcel cc0 cG cF ccom cfv cc0 cF cfv
      cG cfv wceq rmlinj.1 rmlzero.1 cA cB cc0 cG cF fvco3 syl2anc wph cc0 cF
      cfv cc0 cG rmlzero.2 fveq2d eqtrd wph cc0 cG cF ccom cfv cc0 cid cA cres
      cfv cc0 wph cc0 cG cF ccom cid cA cres rmlinj.3 fveq1d wph cc0 cA wcel
      cc0 cid cA cres cfv cc0 wceq rmlzero.1 cA cc0 fvresi syl eqtrd eqtr3d $.
$}

${
  rmlineq.1 $e |- ( ph -> F : A -1-1-onto-> B ) $.
  rmlineq.2 $e |- ( ph -> G : B --> CC ) $.
  rmlineq.3 $e |- ( ph -> ( G o. F ) = ( _I |` A ) ) $.
  $( Once surjectivity holds, the left inverse is exactly the converse of the
    bijection. $)
  rmlineq $p |- ( ph -> `' F = G ) $=
    wph cG cF ccom cF ccnv ccom cF ccnv cG wph cG cF ccom cF ccnv ccom cid cA
      cres cF ccnv ccom cF ccnv wph cG cF ccom cid cA cres cF ccnv rmlineq.3
      coeq1d wph cB cA cF ccnv wf cid cA cres cF ccnv ccom cF ccnv wceq wph cB
      cA cF ccnv wf1o cB cA cF ccnv wf wph cA cB cF wf1o cB cA cF ccnv wf1o
      rmlineq.1 cA cB cF f1ocnv syl cB cA cF ccnv f1of syl cB cA cF ccnv fcoi2
      syl eqtrd wph cG cF ccom cF ccnv ccom cG cF cF ccnv ccom ccom cG cG cF
      cF ccnv coass wph cG cF cF ccnv ccom ccom cG cid cB cres ccom cG wph cF
      cF ccnv ccom cid cB cres cG wph cA cB cF wf1o cF cF ccnv ccom cid cB
      cres wceq rmlineq.1 cA cB cF f1ococnv2 syl coeq2d wph cB cc cG wf cG cid
      cB cres ccom cG wceq rmlineq.2 cB cc cG fcoi1 syl eqtrd eqtrid eqtr3d $.
$}

${
  rmlinv.1 $e |- ( ph -> F : A -1-1-onto-> B ) $.
  rmlinv.2 $e |- ( ph -> G : B --> CC ) $.
  rmlinv.3 $e |- ( ph -> B C_ dom ( CC _D G ) ) $.
  rmlinv.4 $e |- ( ph -> ( G o. F ) = ( _I |` A ) ) $.
  $( A holomorphic left inverse on the target is the holomorphic inverse of a
    bijective candidate. $)
  rmlinv $p |- ( ph -> B C_ dom ( CC _D `' F ) ) $=
    wph cB cc cG cdv co cdm cc cF ccnv cdv co cdm rmlinv.3 wph cc cF ccnv cdv
      co cc cG cdv co wph cF ccnv cG cc cdv wph cA cB cF cG rmlinv.1 rmlinv.2
      rmlinv.4 rmlineq oveq2d dmeqd sseqtrrd $.
$}

${
  rmanres.1 $e |- ( ph -> F : A --> B ) $.
  rmanres.2 $e |- ( ph -> A C_ dom ( CC _D F ) ) $.
  rmanres.3 $e |- ( ph -> S C_ A ) $.
  rmanres.4 $e |- ( ph -> S e. ( TopOpen ` CCfld ) ) $.
  $( Complex differentiation commutes with restriction to an open subset. $)
  rmanresd $p |- ( ph -> ( CC _D ( F |` S ) ) = ( ( CC _D F ) |` S ) ) $=
    wph cc cF cS cres cdv co cc cF cdv co cS ccnfld ctopn cfv cnt cfv cfv cres
      cc cF cdv co cS cres wph cc cc wss cA cc cF wf wa cA cc wss cS cc wss wa
      cc cF cS cres cdv co cc cF cdv co cS ccnfld ctopn cfv cnt cfv cfv cres
      wceq wph cc cc wss cA cc cF wf cc cc wss wph cc ssid a1i wph cA cB cF
      rmanres.1 rmanres.2 rmanf jca wph cA cc wss cS cc wss wph cA cF
      rmanres.2 rmanss wph cS cA cc rmanres.3 wph cA cF rmanres.2 rmanss sstrd
      jca cA cS cc ccnfld ctopn cfv cF ccnfld ctopn cfv ccnfld ctopn cfv eqid
      ccnfld ctopn cfv cc crest co ccnfld ctopn cfv ccnfld ctopn cfv ctop wcel
      ccnfld ctopn cfv cc crest co ccnfld ctopn cfv wceq ccnfld ctopn cfv
      ccnfld ctopn cfv eqid cnfldtop ccnfld ctopn cfv ctop cc unicntop restid
      ax-mp eqcomi dvres syl2anc wph cS ccnfld ctopn cfv cnt cfv cfv cS cc cF
      cdv co wph ccnfld ctopn cfv ctop wcel cS ccnfld ctopn cfv wcel cS ccnfld
      ctopn cfv cnt cfv cfv cS wceq ccnfld ctopn cfv ccnfld ctopn cfv eqid
      cnfldtop rmanres.4 cS ccnfld ctopn cfv isopn3i sylancr reseq2d eqtrd $.
  $( Holomorphicity is preserved by restriction to an open subset. $)
  rmanres $p |- ( ph -> S C_ dom ( CC _D ( F |` S ) ) ) $=
    wph cS cS cc cF cS cres cdv co cdm cS ssid wph cc cF cS cres cdv co cdm cc
      cF cdv co cS cres cdm cS wph cc cF cS cres cdv co cc cF cdv co cS cres
      wph cA cB cS cF rmanres.1 rmanres.2 rmanres.3 rmanres.4 rmanresd dmeqd
      wph cS cc cc cF cdv co cS cres wph cc cF cdv co cdm cc cS cc cF cdv co
      cc cF cdv co cdm cc cc cF cdv co wf wph cF dvfcn a1i wph cS cA cc cF cdv
      co cdm rmanres.3 rmanres.2 sstrd fssresd fdmd eqtrd sseqtrrid $.
$}

${
  rmanbhres.1 $e |- ( ph -> ( F : A -1-1-onto-> B /\ A C_ dom ( CC _D F ) /\ B
    C_ dom ( CC _D `' F ) ) ) $.
  rmanbhres.2 $e |- ( ph -> S C_ A ) $.
  rmanbhres.3 $e |- ( ph -> S e. ( TopOpen ` CCfld ) ) $.
  $( A biholomorphism maps open subsets to open subsets of the complex plane.
    $)
  rmanbhima $p |- ( ph -> ( F " S ) e. ( TopOpen ` CCfld ) ) $=
    wph cF cS cima ccnfld ctopn cfv wcel cF cS cima cB wss wph cF cS cima
      ccnfld ctopn cfv cB crest co wcel cF cS cima ccnfld ctopn cfv wcel cF cS
      cima cB wss wa wph cF ccnfld ctopn cfv cA crest co ccnfld ctopn cfv cB
      crest co chmeo co wcel cS ccnfld ctopn cfv cA crest co wcel cF cS cima
      ccnfld ctopn cfv cB crest co wcel wph cA cB cF rmanbhres.1 rmanbhhom wph
      cS ccnfld ctopn cfv cA crest co wcel cS ccnfld ctopn cfv wcel cS cA wss
      rmanbhres.3 rmanbhres.2 wph ccnfld ctopn cfv ctop wcel cA ccnfld ctopn
      cfv wcel cS ccnfld ctopn cfv cA crest co wcel cS ccnfld ctopn cfv wcel
      cS cA wss wa wb ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtop wph cA
      cB cF wph cA cB cF wf1o cA cB cF wf wph cA cB cF wf1o cA cc cF cdv co
      cdm wss cB cc cF ccnv cdv co cdm wss rmanbhres.1 simp1d cA cB cF f1of
      syl wph cA cB cF wf1o cA cc cF cdv co cdm wss cB cc cF ccnv cdv co cdm
      wss rmanbhres.1 simp2d rmanop cA cS ccnfld ctopn cfv restopn2 sylancr
      mpbir2and cS cF ccnfld ctopn cfv cA crest co ccnfld ctopn cfv cB crest
      co hmeoima syl2anc wph ccnfld ctopn cfv ctop wcel cB ccnfld ctopn cfv
      wcel cF cS cima ccnfld ctopn cfv cB crest co wcel cF cS cima ccnfld
      ctopn cfv wcel cF cS cima cB wss wa wb ccnfld ctopn cfv ccnfld ctopn cfv
      eqid cnfldtop wph cA cB cF rmanbhres.1 rmanbhop cB cF cS cima ccnfld
      ctopn cfv restopn2 sylancr mpbid simpld $.
  $( Restrict a biholomorphism to an open subset, with its actual image as
    target. $)
  rmanbhres $p |- ( ph -> ( ( F |` S ) : S -1-1-onto-> ( F " S ) /\ S C_ dom (
    CC _D ( F |` S ) ) /\ ( F " S ) C_ dom ( CC _D `' ( F |` S ) ) ) ) $=
    wph cS cF cS cima cF cS cres wf1o cS cc cF cS cres cdv co cdm wss cF cS
      cima cc cF cS cres ccnv cdv co cdm wss wph cA cB cF wf1 cS cA wss cS cF
      cS cima cF cS cres wf1o wph cA cB cF wf1o cA cB cF wf1 wph cA cB cF wf1o
      cA cc cF cdv co cdm wss cB cc cF ccnv cdv co cdm wss rmanbhres.1 simp1d
      cA cB cF f1of1 syl rmanbhres.2 cA cB cS cF f1ores syl2anc wph cA cB cS
      cF wph cA cB cF wf1o cA cB cF wf wph cA cB cF wf1o cA cc cF cdv co cdm
      wss cB cc cF ccnv cdv co cdm wss rmanbhres.1 simp1d cA cB cF f1of syl
      wph cA cB cF wf1o cA cc cF cdv co cdm wss cB cc cF ccnv cdv co cdm wss
      rmanbhres.1 simp2d rmanbhres.2 rmanbhres.3 rmanres wph cF cS cima cc cF
      ccnv cF cS cima cres cdv co cdm cc cF cS cres ccnv cdv co cdm wph cB cA
      cF cS cima cF ccnv wph cB cA cF ccnv wf1o cB cA cF ccnv wf wph cA cB cF
      wf1o cB cA cF ccnv wf1o wph cA cB cF wf1o cA cc cF cdv co cdm wss cB cc
      cF ccnv cdv co cdm wss rmanbhres.1 simp1d cA cB cF f1ocnv syl cB cA cF
      ccnv f1of syl wph cA cB cF wf1o cA cc cF cdv co cdm wss cB cc cF ccnv
      cdv co cdm wss rmanbhres.1 simp3d wph cA cB cF cS wph cA cB cF wf1o cA
      cB cF wf wph cA cB cF wf1o cA cc cF cdv co cdm wss cB cc cF ccnv cdv co
      cdm wss rmanbhres.1 simp1d cA cB cF f1of syl fimassd wph cA cB cS cF
      rmanbhres.1 rmanbhres.2 rmanbhres.3 rmanbhima rmanres wph cc cF cS cres
      ccnv cdv co cc cF ccnv cF cS cima cres cdv co wph cF cS cres ccnv cF
      ccnv cF cS cima cres cc cdv wph cF ccnv wfun cF cS cres ccnv cF ccnv cF
      cS cima cres wceq wph cB cA cF ccnv wph cB cA cF ccnv wf1o cB cA cF ccnv
      wf wph cA cB cF wf1o cB cA cF ccnv wf1o wph cA cB cF wf1o cA cc cF cdv
      co cdm wss cB cc cF ccnv cdv co cdm wss rmanbhres.1 simp1d cA cB cF
      f1ocnv syl cB cA cF ccnv f1of syl ffund cS cF funcnvres syl oveq2d dmeqd
      sseqtrrd 3jca $.
$}

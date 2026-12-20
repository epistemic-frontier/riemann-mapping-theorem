
${
  rmctrl243.1 $e |- ( ph -> ( C : A -1-1-onto-> B /\ A C_ dom ( CC _D C ) /\ B
    C_ dom ( CC _D `' C ) ) ) $.
  $( Shared derivation using syl, simp1d, f1of. $)
  rmctrl243 $p |- ( ph -> C : A --> B ) $=
    wph cA cB cC wf1o cA cB cC wf wph cA cB cC wf1o cA cc cC cdv co cdm wss cB
      cc cC ccnv cdv co cdm wss rmctrl243.1 simp1d cA cB cC f1of syl $.
$}
${
  rmanbh.f $e |- ( ph -> ( F : A -1-1-onto-> B /\ A C_ dom ( CC _D F ) /\ B C_
    dom ( CC _D `' F ) ) ) $.
  $( The inverse of a biholomorphism is a biholomorphism. $)
  rmanbhsym $p |- ( ph -> ( `' F : B -1-1-onto-> A /\ B C_ dom ( CC _D `' F )
    /\ A C_ dom ( CC _D `' `' F ) ) ) $=
    wph cB cA cF ccnv wf1o cB cc cF ccnv cdv co cdm wss cA cc cF ccnv ccnv cdv
      co cdm wss wph cA cB cF wf1o cB cA cF ccnv wf1o wph cA cB cF wf1o cA cc
      cF cdv co cdm wss cB cc cF ccnv cdv co cdm wss rmanbh.f simp1d cA cB cF
      f1ocnv syl wph cA cB cF wf1o cA cc cF cdv co cdm wss cB cc cF ccnv cdv
      co cdm wss rmanbh.f simp3d wph cA cc cF cdv co cdm cc cF ccnv ccnv cdv
      co cdm wph cA cB cF wf1o cA cc cF cdv co cdm wss cB cc cF ccnv cdv co
      cdm wss rmanbh.f simp2d wph cc cF ccnv ccnv cdv co cc cF cdv co wph cF
      ccnv ccnv cF cc cdv wph cF wrel cF ccnv ccnv cF wceq wph cA cB cF wph cA
      cB cF wf1o cA cB cF wf wph cA cB cF wf1o cA cc cF cdv co cdm wss cB cc
      cF ccnv cdv co cdm wss rmanbh.f simp1d cA cB cF f1of syl freld cF dfrel2
      sylib oveq2d dmeqd sseqtrrd 3jca $.
  $( The target of a biholomorphism is open. $)
  rmanbhop $p |- ( ph -> B e. ( TopOpen ` CCfld ) ) $=
    wph cB cA cF ccnv wph cB cA cF ccnv wf1o cB cA cF ccnv wf wph cA cB cF
      wf1o cB cA cF ccnv wf1o wph cA cB cF wf1o cA cc cF cdv co cdm wss cB cc
      cF ccnv cdv co cdm wss rmanbh.f simp1d cA cB cF f1ocnv syl cB cA cF ccnv
      f1of syl wph cA cB cF wf1o cA cc cF cdv co cdm wss cB cc cF ccnv cdv co
      cdm wss rmanbh.f simp3d rmanop $.
  $( A biholomorphism is a homeomorphism of the induced complex topologies. $)
  rmanbhhom $p |- ( ph -> F e. ( ( ( TopOpen ` CCfld ) |`t A ) Homeo ( (
    TopOpen ` CCfld ) |`t B ) ) ) $=
    wph cF ccnfld ctopn cfv cA crest co ccnfld ctopn cfv cB crest co ccn co
      wcel cF ccnv ccnfld ctopn cfv cB crest co ccnfld ctopn cfv cA crest co
      ccn co wcel wa cF ccnfld ctopn cfv cA crest co ccnfld ctopn cfv cB crest
      co chmeo co wcel wph cF ccnfld ctopn cfv cA crest co ccnfld ctopn cfv cB
      crest co ccn co wcel cF ccnv ccnfld ctopn cfv cB crest co ccnfld ctopn
      cfv cA crest co ccn co wcel wph cF cA cB ccncf co ccnfld ctopn cfv cA
      crest co ccnfld ctopn cfv cB crest co ccn co wph cA cB cF wph cA cB cF
      rmanbh.f rmctrl243 wph cA cB cF wf1o cA cc cF cdv co cdm wss cB cc cF
      ccnv cdv co cdm wss rmanbh.f simp2d wph cB cF ccnv wph cA cB cF wf1o cA
      cc cF cdv co cdm wss cB cc cF ccnv cdv co cdm wss rmanbh.f simp3d rmanss
      rmancnb wph cA cc wss cB cc wss cA cB ccncf co ccnfld ctopn cfv cA crest
      co ccnfld ctopn cfv cB crest co ccn co wceq wph cA cF wph cA cB cF wf1o
      cA cc cF cdv co cdm wss cB cc cF ccnv cdv co cdm wss rmanbh.f simp2d
      rmanss wph cB cF ccnv wph cA cB cF wf1o cA cc cF cdv co cdm wss cB cc cF
      ccnv cdv co cdm wss rmanbh.f simp3d rmanss cA cB ccnfld ctopn cfv ccnfld
      ctopn cfv cA crest co ccnfld ctopn cfv cB crest co ccnfld ctopn cfv eqid
      ccnfld ctopn cfv cA crest co eqid ccnfld ctopn cfv cB crest co eqid
      cncfcn syl2anc eleqtrd wph cF ccnv cB cA ccncf co ccnfld ctopn cfv cB
      crest co ccnfld ctopn cfv cA crest co ccn co wph cB cA cF ccnv wph cB cA
      cF ccnv wf1o cB cA cF ccnv wf wph cA cB cF wf1o cB cA cF ccnv wf1o wph
      cA cB cF wf1o cA cc cF cdv co cdm wss cB cc cF ccnv cdv co cdm wss
      rmanbh.f simp1d cA cB cF f1ocnv syl cB cA cF ccnv f1of syl wph cA cB cF
      wf1o cA cc cF cdv co cdm wss cB cc cF ccnv cdv co cdm wss rmanbh.f
      simp3d wph cA cF wph cA cB cF wf1o cA cc cF cdv co cdm wss cB cc cF ccnv
      cdv co cdm wss rmanbh.f simp2d rmanss rmancnb wph cB cc wss cA cc wss cB
      cA ccncf co ccnfld ctopn cfv cB crest co ccnfld ctopn cfv cA crest co
      ccn co wceq wph cB cF ccnv wph cA cB cF wf1o cA cc cF cdv co cdm wss cB
      cc cF ccnv cdv co cdm wss rmanbh.f simp3d rmanss wph cA cF wph cA cB cF
      wf1o cA cc cF cdv co cdm wss cB cc cF ccnv cdv co cdm wss rmanbh.f
      simp2d rmanss cB cA ccnfld ctopn cfv ccnfld ctopn cfv cB crest co ccnfld
      ctopn cfv cA crest co ccnfld ctopn cfv eqid ccnfld ctopn cfv cB crest co
      eqid ccnfld ctopn cfv cA crest co eqid cncfcn syl2anc eleqtrd jca cF
      ccnfld ctopn cfv cA crest co ccnfld ctopn cfv cB crest co ishmeo sylibr $.
  rmanbh.g $e |- ( ph -> ( G : B -1-1-onto-> C /\ B C_ dom ( CC _D G ) /\ C C_
    dom ( CC _D `' G ) ) ) $.
  $( Compose biholomorphisms and use the reversed composition for the inverse.
    $)
  rmanbhco $p |- ( ph -> ( ( G o. F ) : A -1-1-onto-> C /\ A C_ dom ( CC _D (
    G o. F ) ) /\ C C_ dom ( CC _D `' ( G o. F ) ) ) ) $=
    wph cA cC cG cF ccom wf1o cA cc cG cF ccom cdv co cdm wss cC cc cG cF ccom
      ccnv cdv co cdm wss wph cB cC cG wf1o cA cB cF wf1o cA cC cG cF ccom
      wf1o wph cB cC cG wf1o cB cc cG cdv co cdm wss cC cc cG ccnv cdv co cdm
      wss rmanbh.g simp1d wph cA cB cF wf1o cA cc cF cdv co cdm wss cB cc cF
      ccnv cdv co cdm wss rmanbh.f simp1d cA cB cC cG cF f1oco syl2anc wph cA
      cB cC cF cG wph cA cB cF rmanbh.f rmctrl243 wph cB cC cG rmanbh.g
      rmctrl243 wph cA cB cF wf1o cA cc cF cdv co cdm wss cB cc cF ccnv cdv co
      cdm wss rmanbh.f simp2d wph cB cC cG wf1o cB cc cG cdv co cdm wss cC cc
      cG ccnv cdv co cdm wss rmanbh.g simp2d rmancomp wph cC cc cF ccnv cG
      ccnv ccom cdv co cdm cc cG cF ccom ccnv cdv co cdm wph cC cB cA cG ccnv
      cF ccnv wph cC cB cG ccnv wf1o cC cB cG ccnv wf wph cB cC cG wf1o cC cB
      cG ccnv wf1o wph cB cC cG wf1o cB cc cG cdv co cdm wss cC cc cG ccnv cdv
      co cdm wss rmanbh.g simp1d cB cC cG f1ocnv syl cC cB cG ccnv f1of syl
      wph cB cA cF ccnv wf1o cB cA cF ccnv wf wph cA cB cF wf1o cB cA cF ccnv
      wf1o wph cA cB cF wf1o cA cc cF cdv co cdm wss cB cc cF ccnv cdv co cdm
      wss rmanbh.f simp1d cA cB cF f1ocnv syl cB cA cF ccnv f1of syl wph cB cC
      cG wf1o cB cc cG cdv co cdm wss cC cc cG ccnv cdv co cdm wss rmanbh.g
      simp3d wph cA cB cF wf1o cA cc cF cdv co cdm wss cB cc cF ccnv cdv co
      cdm wss rmanbh.f simp3d rmancomp cc cG cF ccom ccnv cdv co cc cF ccnv cG
      ccnv ccom cdv co cG cF ccom ccnv cF ccnv cG ccnv ccom cc cdv cG cF cnvco
      oveq2i dmeqi sseqtrrdi 3jca $.
$}

${
  $d f g h $.
  $d f A $.
  $d f B $.
  $d f C $.
  $d g A $.
  $d g B $.
  $d g C $.
  $d h A $.
  $d h B $.
  $d h C $.
  $d g ph $.
  $d h ph $.
  rmanbhtr.a $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmanbhtr.f $e |- ( ph -> E. f ( f : A -1-1-onto-> B /\ A C_ dom ( CC _D f )
    /\ B C_ dom ( CC _D `' f ) ) ) $.
  rmanbhtr.g $e |- ( ph -> E. f ( f : B -1-1-onto-> C /\ B C_ dom ( CC _D f )
    /\ C C_ dom ( CC _D `' f ) ) ) $.
  $( Transitivity of the existence of biholomorphic maps.  This reduces the
    mapping problem to a biholomorphically embedded source. $)
  rmanbhtr $p |- ( ph -> E. f ( f : A -1-1-onto-> C /\ A C_ dom ( CC _D f ) /\
    C C_ dom ( CC _D `' f ) ) ) $=
    wph cA cB vg cv wf1o cA cc vg cv cdv co cdm wss cB cc vg cv ccnv cdv co
      cdm wss w3a cA cC vf cv wf1o cA cc vf cv cdv co cdm wss cC cc vf cv ccnv
      cdv co cdm wss w3a vf wex vg wph cA cB vf cv wf1o cA cc vf cv cdv co cdm
      wss cB cc vf cv ccnv cdv co cdm wss w3a vf wex cA cB vg cv wf1o cA cc vg
      cv cdv co cdm wss cB cc vg cv ccnv cdv co cdm wss w3a vg wex rmanbhtr.f
      cA cB vf cv wf1o cA cc vf cv cdv co cdm wss cB cc vf cv ccnv cdv co cdm
      wss w3a cA cB vg cv wf1o cA cc vg cv cdv co cdm wss cB cc vg cv ccnv cdv
      co cdm wss w3a vf vg cA cB vf vg cv rmbheq cbvexv sylib wph cA cB vg cv
      wf1o cA cc vg cv cdv co cdm wss cB cc vg cv ccnv cdv co cdm wss w3a wa
      cB cC vh cv wf1o cB cc vh cv cdv co cdm wss cC cc vh cv ccnv cdv co cdm
      wss w3a cA cC vf cv wf1o cA cc vf cv cdv co cdm wss cC cc vf cv ccnv cdv
      co cdm wss w3a vf wex vh wph cB cC vh cv wf1o cB cc vh cv cdv co cdm wss
      cC cc vh cv ccnv cdv co cdm wss w3a vh wex cA cB vg cv wf1o cA cc vg cv
      cdv co cdm wss cB cc vg cv ccnv cdv co cdm wss w3a wph cB cC vf cv wf1o
      cB cc vf cv cdv co cdm wss cC cc vf cv ccnv cdv co cdm wss w3a vf wex cB
      cC vh cv wf1o cB cc vh cv cdv co cdm wss cC cc vh cv ccnv cdv co cdm wss
      w3a vh wex rmanbhtr.g cB cC vf cv wf1o cB cc vf cv cdv co cdm wss cC cc
      vf cv ccnv cdv co cdm wss w3a cB cC vh cv wf1o cB cc vh cv cdv co cdm
      wss cC cc vh cv ccnv cdv co cdm wss w3a vf vh cB cC vf vh cv rmbheq
      cbvexv sylib adantr wph cA cB vg cv wf1o cA cc vg cv cdv co cdm wss cB
      cc vg cv ccnv cdv co cdm wss w3a wa cB cC vh cv wf1o cB cc vh cv cdv co
      cdm wss cC cc vh cv ccnv cdv co cdm wss w3a wa cA cC vf vh cv vg cv ccom
      wph cA cB vg cv wf1o cA cc vg cv cdv co cdm wss cB cc vg cv ccnv cdv co
      cdm wss w3a wa cA ccnfld ctopn cfv wcel cB cC vh cv wf1o cB cc vh cv cdv
      co cdm wss cC cc vh cv ccnv cdv co cdm wss w3a wph cA ccnfld ctopn cfv
      wcel cA cB vg cv wf1o cA cc vg cv cdv co cdm wss cB cc vg cv ccnv cdv co
      cdm wss w3a rmanbhtr.a adantr adantr wph cA cB vg cv wf1o cA cc vg cv
      cdv co cdm wss cB cc vg cv ccnv cdv co cdm wss w3a wa cB cC vh cv wf1o
      cB cc vh cv cdv co cdm wss cC cc vh cv ccnv cdv co cdm wss w3a wa cA cB
      cC vg cv vh cv wph cA cB vg cv wf1o cA cc vg cv cdv co cdm wss cB cc vg
      cv ccnv cdv co cdm wss w3a wa cA cB vg cv wf1o cA cc vg cv cdv co cdm
      wss cB cc vg cv ccnv cdv co cdm wss w3a cB cC vh cv wf1o cB cc vh cv cdv
      co cdm wss cC cc vh cv ccnv cdv co cdm wss w3a wph cA cB vg cv wf1o cA
      cc vg cv cdv co cdm wss cB cc vg cv ccnv cdv co cdm wss w3a simpr adantr
      wph cA cB vg cv wf1o cA cc vg cv cdv co cdm wss cB cc vg cv ccnv cdv co
      cdm wss w3a wa cB cC vh cv wf1o cB cc vh cv cdv co cdm wss cC cc vh cv
      ccnv cdv co cdm wss w3a simpr rmanbhco rmbhex exlimddv exlimddv $.
$}

${
  $d f g $.
  $d f A $.
  $d f B $.
  $d g A $.
  $d g B $.
  $d g ph $.
  rmanbhrev.f $e |- ( ph -> E. f ( f : A -1-1-onto-> B /\ A C_ dom ( CC _D f )
    /\ B C_ dom ( CC _D `' f ) ) ) $.
  $( Symmetry of the existence of biholomorphic maps. $)
  rmanbhrev $p |- ( ph -> E. f ( f : B -1-1-onto-> A /\ B C_ dom ( CC _D f )
    /\ A C_ dom ( CC _D `' f ) ) ) $=
    wph cA cB vg cv wf1o cA cc vg cv cdv co cdm wss cB cc vg cv ccnv cdv co
      cdm wss w3a cB cA vf cv wf1o cB cc vf cv cdv co cdm wss cA cc vf cv ccnv
      cdv co cdm wss w3a vf wex vg wph cA cB vf cv wf1o cA cc vf cv cdv co cdm
      wss cB cc vf cv ccnv cdv co cdm wss w3a vf wex cA cB vg cv wf1o cA cc vg
      cv cdv co cdm wss cB cc vg cv ccnv cdv co cdm wss w3a vg wex rmanbhrev.f
      cA cB vf cv wf1o cA cc vf cv cdv co cdm wss cB cc vf cv ccnv cdv co cdm
      wss w3a cA cB vg cv wf1o cA cc vg cv cdv co cdm wss cB cc vg cv ccnv cdv
      co cdm wss w3a vf vg cA cB vf vg cv rmbheq cbvexv sylib wph cA cB vg cv
      wf1o cA cc vg cv cdv co cdm wss cB cc vg cv ccnv cdv co cdm wss w3a wa
      cB cA vf vg cv ccnv wph cA cB vg cv wf1o cA cc vg cv cdv co cdm wss cB
      cc vg cv ccnv cdv co cdm wss w3a wa cA cB vg cv wph cA cB vg cv wf1o cA
      cc vg cv cdv co cdm wss cB cc vg cv ccnv cdv co cdm wss w3a simpr
      rmanbhop wph cA cB vg cv wf1o cA cc vg cv cdv co cdm wss cB cc vg cv
      ccnv cdv co cdm wss w3a wa cA cB vg cv wph cA cB vg cv wf1o cA cc vg cv
      cdv co cdm wss cB cc vg cv ccnv cdv co cdm wss w3a simpr rmanbhsym
      rmbhex exlimddv $.
  $( The target in the existential biholomorphism predicate is open. $)
  rmanbheop $p |- ( ph -> B e. ( TopOpen ` CCfld ) ) $=
    wph cA cB vg cv wf1o cA cc vg cv cdv co cdm wss cB cc vg cv ccnv cdv co
      cdm wss w3a cB ccnfld ctopn cfv wcel vg wph cA cB vf cv wf1o cA cc vf cv
      cdv co cdm wss cB cc vf cv ccnv cdv co cdm wss w3a vf wex cA cB vg cv
      wf1o cA cc vg cv cdv co cdm wss cB cc vg cv ccnv cdv co cdm wss w3a vg
      wex rmanbhrev.f cA cB vf cv wf1o cA cc vf cv cdv co cdm wss cB cc vf cv
      ccnv cdv co cdm wss w3a cA cB vg cv wf1o cA cc vg cv cdv co cdm wss cB
      cc vg cv ccnv cdv co cdm wss w3a vf vg cA cB vf vg cv rmbheq cbvexv
      sylib wph cA cB vg cv wf1o cA cc vg cv cdv co cdm wss cB cc vg cv ccnv
      cdv co cdm wss w3a wa cA cB vg cv wph cA cB vg cv wf1o cA cc vg cv cdv
      co cdm wss cB cc vg cv ccnv cdv co cdm wss w3a simpr rmanbhop exlimddv
      $.
$}

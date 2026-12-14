${
  $d x z f s $.
  $d s F $.
  $( A nonempty complex derivative requires a complex-valued function.  This
    follows from the dependent domain of the derivative operator. $)
  rmandvtype $p |- ( ( CC _D F ) =/= (/) -> F : dom F --> CC ) $=
    cc cF cdv co c0 wne cF cc cc cpm co wcel cF cdm cc cF wf cc cF cdv co c0
      wne cc cF cop cdv cdm wcel cF cc cc cpm co wcel cc cF cdv co c0 wne cc
      cF cop cdv cdm wcel cdv cc cF cop csn cres wfun cc cF cdv ovn0dmfun
      simpld cc cF cop cdv cdm wcel cc cF cop vs cc cpw vs cv csn cc vs cv cpm
      co cxp ciun wcel cF cc cc cpm co wcel cdv cdm vs cc cpw vs cv csn cc vs
      cv cpm co cxp ciun cc cF cop vs vf cc cpw cc vs cv cpm co vx vf cv cdm
      ccnfld ctopn cfv vs cv crest co cnt cfv cfv vx cv csn vz vf cv cdm vx cv
      csn cdif vz cv vf cv cfv vx cv vf cv cfv cmin co vz cv vx cv cmin co
      cdiv co cmpt vx cv climc co cxp ciun cdv vx vz vf vs df-dv dmmpossx
      sseli cc cF cop vs cc cpw vs cv csn cc vs cv cpm co cxp ciun wcel cc cc
      cpw wcel cF cc cc cpm co wcel vs cc cpw cc vs cv cpm co cc cF cc cc cpm
      co vs cv cc cc cpm oveq2 opeliunxp2 simprbi syl syl cF cc cc cpm co wcel
      cF cdm cc cF wf cF cdm cc wss cc cc cF elpmi simpld syl $.
$}

  $( A single point of differentiability suffices to determine the complex
    codomain. $)
  rmandvf $p |- ( A e. dom ( CC _D F ) -> F : dom F --> CC ) $=
    cA cc cF cdv co cdm wcel cc cF cdv co c0 wne cF cdm cc cF wf cA cc cF cdv
      co cdm wcel cc cF cdv co cA cA cc cF cdv co cfv cop cA cc cF cdv co cdm
      wcel cA cA cc cF cdv co cfv cc cF cdv co wbr cA cA cc cF cdv co cfv cop
      cc cF cdv co wcel cA cc cF cdv co cdm wcel cc cF cdv co cdm cc cc cF cdv
      co wf cA cc cF cdv co cdm wcel cA cA cc cF cdv co cfv cc cF cdv co wbr
      cF dvfcn cA cc cF cdv co cdm wcel id cc cF cdv co cdm cc cc cF cdv co cA
      ffvbr sylancr cA cA cc cF cdv co cfv cc cF cdv co df-br sylib ne0d cF
      rmandvtype syl $.
${
  $d x ph $.
  $d x A $.
  $d x F $.
  rmanf.f $e |- ( ph -> F : A --> B ) $.
  rmanf.h $e |- ( ph -> A C_ dom ( CC _D F ) ) $.
  $( A function differentiable at every point has complex values.  The domain
    may be empty. $)
  rmanf $p |- ( ph -> F : A --> CC ) $=
    wph cF cA wfn vx cv cF cfv cc wcel vx cA wral wa cA cc cF wf wph cF cA wfn
      vx cv cF cfv cc wcel vx cA wral wph cA cB cF rmanf.f ffnd wph vx cv cF
      cfv cc wcel vx cA wph vx cv cA wcel wa cF cdm cc vx cv cF wph vx cv cA
      wcel wa vx cv cc cF cdv co cdm wcel cF cdm cc cF wf wph cA cc cF cdv co
      cdm vx cv rmanf.h sselda vx cv cF rmandvf syl wph vx cv cA wcel wa vx cv
      cA cF cdm wph vx cv cA wcel simpr wph cF cdm cA wceq vx cv cA wcel wph
      cA cB cF rmanf.f fdmd adantr eleqtrrd ffvelcdmd ralrimiva jca vx cA cc
      cF ffnfv sylibr $.
$}

${
  rmanss.h $e |- ( ph -> A C_ dom ( CC _D F ) ) $.
  $( Every point of complex differentiability belongs to the complex plane. $)
  rmanss $p |- ( ph -> A C_ CC ) $=
    wph cA cc cF cdv co cdm cc rmanss.h cc cF dvbsss sstrdi $.
$}

${
  $d x ph $.
  $d x A $.
  $d x F $.
  $d x G $.
  rmancomp.f $e |- ( ph -> F : A --> B ) $.
  rmancomp.g $e |- ( ph -> G : B --> C ) $.
  rmancomp.d $e |- ( ph -> A C_ dom ( CC _D F ) ) $.
  rmancomp.e $e |- ( ph -> B C_ dom ( CC _D G ) ) $.
  $( Composition preserves holomorphicity.  The complex-valuedness
    requirements follow from differentiability, even when a codomain has extra
    elements. $)
  rmancomp $p |- ( ph -> A C_ dom ( CC _D ( G o. F ) ) ) $=
    wph vx cA cc cG cF ccom cdv co cdm wph vx cv cA wcel wa vx cv vx cv cF cfv
      cc cG cdv co cfv vx cv cc cF cdv co cfv cmul co cc cG cF ccom cdv co wbr
      vx cv cc cG cF ccom cdv co cdm wcel wph vx cv cA wcel wa vx cv cc cc cG
      cF ccnfld ctopn cfv vx cv cF cfv cc cG cdv co cfv vx cv cc cF cdv co cfv
      cB cA wph cB cc cG wf vx cv cA wcel wph cB cC cG rmancomp.g rmancomp.e
      rmanf adantr wph cB cc wss vx cv cA wcel wph cB cG rmancomp.e rmanss
      adantr wph cA cB cF wf vx cv cA wcel rmancomp.f adantr wph cA cc wss vx
      cv cA wcel wph cA cF rmancomp.d rmanss adantr cc cc wss wph vx cv cA
      wcel wa cc ssid a1i cc cc wss wph vx cv cA wcel wa cc ssid a1i wph vx cv
      cA wcel wa cc cG cdv co cdm cc cc cG cdv co wf vx cv cF cfv cc cG cdv co
      cdm wcel vx cv cF cfv vx cv cF cfv cc cG cdv co cfv cc cG cdv co wbr cG
      dvfcn wph vx cv cA wcel wa cB cc cG cdv co cdm vx cv cF cfv wph cB cc cG
      cdv co cdm wss vx cv cA wcel rmancomp.e adantr wph cA cB vx cv cF
      rmancomp.f ffvelcdmda sseldd cc cG cdv co cdm cc cc cG cdv co vx cv cF
      cfv ffvbr sylancr wph vx cv cA wcel wa cc cF cdv co cdm cc cc cF cdv co
      wf vx cv cc cF cdv co cdm wcel vx cv vx cv cc cF cdv co cfv cc cF cdv co
      wbr cF dvfcn wph cA cc cF cdv co cdm vx cv rmancomp.d sselda cc cF cdv
      co cdm cc cc cF cdv co vx cv ffvbr sylancr ccnfld ctopn cfv eqid dvcobr
      vx cv vx cv cF cfv cc cG cdv co cfv vx cv cc cF cdv co cfv cmul co cc cG
      cF ccom cdv co cc cG cF ccom reldv releldmi syl ssd $.
$}

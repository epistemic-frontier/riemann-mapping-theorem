${
  rmanop.f $e |- ( ph -> F : A --> B ) $.
  rmanop.d $e |- ( ph -> A C_ dom ( CC _D F ) ) $.
  $( The full domain of the derivative of a holomorphic function. $)
  rmandmeq $p |- ( ph -> dom ( CC _D F ) = A ) $=
    wph cc cF cdv co cdm cA wph cA cc cF cc cc wss wph cc ssid a1i wph cA cB
      cF rmanop.f rmanop.d rmanf wph cA cF rmanop.d rmanss dvbss rmanop.d
      eqssd $.
  $( Holomorphicity on the whole domain implies that the domain is open, since
    complex differentiation uses interior points. $)
  rmanop $p |- ( ph -> A e. ( TopOpen ` CCfld ) ) $=
    wph cA cA ccnfld ctopn cfv cnt cfv cfv ccnfld ctopn cfv wph cA cA ccnfld
      ctopn cfv cnt cfv cfv wph cA cc cF cdv co cdm cA ccnfld ctopn cfv cnt
      cfv cfv rmanop.d wph cA cc cF ccnfld ctopn cfv ccnfld ctopn cfv cc cc
      wss wph cc ssid a1i wph cA cB cF rmanop.f rmanop.d rmanf wph cA cF
      rmanop.d rmanss ccnfld ctopn cfv cc crest co ccnfld ctopn cfv ccnfld
      ctopn cfv ctop wcel ccnfld ctopn cfv cc crest co ccnfld ctopn cfv wceq
      ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtop ccnfld ctopn cfv ctop cc
      unicntop restid ax-mp eqcomi ccnfld ctopn cfv eqid dvbssntr sstrd wph
      ccnfld ctopn cfv ctop wcel cA cc wss cA ccnfld ctopn cfv cnt cfv cfv cA
      wss ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtop wph cA cF rmanop.d
      rmanss cA ccnfld ctopn cfv cc unicntop ntrss2 sylancr eqssd wph ccnfld
      ctopn cfv ctop wcel cA cc wss cA ccnfld ctopn cfv cnt cfv cfv ccnfld
      ctopn cfv wcel ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtop wph cA cF
      rmanop.d rmanss cA ccnfld ctopn cfv cc unicntop ntropn sylancr eqeltrd
      $.
  $( A holomorphic function is continuous into the complex plane. $)
  rmancn $p |- ( ph -> F e. ( A -cn-> CC ) ) $=
    wph cc cc wss cA cc cF wf cA cc wss w3a cc cF cdv co cdm cA wceq cF cA cc
      ccncf co wcel wph cc cc wss cA cc cF wf cA cc wss cc cc wss wph cc ssid
      a1i wph cA cB cF rmanop.f rmanop.d rmanf wph cA cF rmanop.d rmanss 3jca
      wph cA cB cF rmanop.f rmanop.d rmandmeq cA cc cF dvcn syl2anc $.
  rmancnb.b $e |- ( ph -> B C_ CC ) $.
  $( Continuity also holds with any complex codomain containing the image. $)
  rmancnb $p |- ( ph -> F e. ( A -cn-> B ) ) $=
    wph cF cA cB ccncf co wcel cA cB cF wf rmanop.f wph cB cc wss cF cA cc
      ccncf co wcel cF cA cB ccncf co wcel cA cB cF wf wb rmancnb.b wph cA cB
      cF rmanop.f rmanop.d rmancn cA cc cB cF cncfcdm syl2anc mpbird $.
$}

${
  $d x ph $.
  $d x B $.
  $d x F $.
  rmaninv.b $e |- ( ph -> B e. ( TopOpen ` CCfld ) ) $.
  rmaninv.f $e |- ( ph -> F : A -1-1-onto-> B ) $.
  rmaninv.d $e |- ( ph -> A C_ dom ( CC _D F ) ) $.
  rmaninv.c $e |- ( ph -> `' F e. ( B -cn-> A ) ) $.
  rmaninv.n $e |- ( ph -> -. 0 e. ran ( CC _D F ) ) $.
  $( A holomorphic bijection onto an open set with continuous inverse and
    nowhere vanishing derivative has a holomorphic inverse. $)
  rmaninv $p |- ( ph -> B C_ dom ( CC _D `' F ) ) $=
    wph vx cB cc cF ccnv cdv co cdm wph vx cv cB wcel wa vx cv cF ccnv cfv cF
      cfv vx cv cc cF ccnv cdv co cdm wph vx cv cB wcel wa cA cB cF wf1o vx cv
      cB wcel vx cv cF ccnv cfv cF cfv vx cv wceq wph cA cB cF wf1o vx cv cB
      wcel rmaninv.f adantr wph vx cv cB wcel simpr cA cB vx cv cF f1ocnvfv2
      syl2anc wph vx cv cB wcel wa vx cv cF ccnv cfv cF cfv c1 vx cv cF ccnv
      cfv cc cF cdv co cfv cdiv co cc cF ccnv cdv co wbr vx cv cF ccnv cfv cF
      cfv cc cF ccnv cdv co cdm wcel wph vx cv cB wcel wa vx cv cF ccnv cfv cc
      cF ccnfld ctopn cfv ccnfld ctopn cfv cA cB ccnfld ctopn cfv eqid ccnfld
      ctopn cfv cc crest co ccnfld ctopn cfv ccnfld ctopn cfv ctop wcel ccnfld
      ctopn cfv cc crest co ccnfld ctopn cfv wceq ccnfld ctopn cfv ccnfld
      ctopn cfv eqid cnfldtop ccnfld ctopn cfv ctop cc unicntop restid ax-mp
      eqcomi cc cr cc cpr wcel wph vx cv cB wcel wa cnelprrecn a1i wph cB
      ccnfld ctopn cfv wcel vx cv cB wcel rmaninv.b adantr wph cA cB cF wf1o
      vx cv cB wcel rmaninv.f adantr wph cF ccnv cB cA ccncf co wcel vx cv cB
      wcel rmaninv.c adantr wph cc cF cdv co cdm cA wceq vx cv cB wcel wph cA
      cB cF wph cA cB cF wf1o cA cB cF wf rmaninv.f cA cB cF f1of syl
      rmaninv.d rmandmeq adantr wph cc0 cc cF cdv co crn wcel wn vx cv cB wcel
      rmaninv.n adantr wph vx cv cB wcel wa cA cB cF wf1o vx cv cB wcel vx cv
      cF ccnv cfv cA wcel wph cA cB cF wf1o vx cv cB wcel rmaninv.f adantr wph
      vx cv cB wcel simpr cA cB vx cv cF f1ocnvdm syl2anc dvcnvlem vx cv cF
      ccnv cfv cF cfv c1 vx cv cF ccnv cfv cc cF cdv co cfv cdiv co cc cF ccnv
      cdv co cc cF ccnv reldv releldmi syl eqeltrrd ssd $.
$}

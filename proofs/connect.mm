${
  rmanpush.1 $e |- ( ph -> J e. SConn ) $.
  rmanpush.2 $e |- ( ph -> F e. ( J Cn K ) ) $.
  rmanpush.3 $e |- ( ph -> G e. ( II Cn J ) ) $.
  rmanpush.4 $e |- ( ph -> ( G ` 0 ) = ( G ` 1 ) ) $.
  $( Postcomposition carries the contraction of a loop to a contraction of its
    image, with the correct constant endpoint path. $)
  rmanpush $p |- ( ph -> ( F o. G ) ( ~=ph ` K ) ( ( 0 [,] 1 ) X. { ( ( F o. G
    ) ` 0 ) } ) ) $=
    wph cF cG ccom cF cc0 c1 cicc co cc0 cG cfv csn cxp ccom cc0 c1 cicc co
      cc0 cF cG ccom cfv csn cxp cK cphtpc cfv wph cF cG cc0 c1 cicc co cc0 cG
      cfv csn cxp cJ cK wph cJ csconn wcel cG cii cJ ccn co wcel cc0 cG cfv c1
      cG cfv wceq cG cc0 c1 cicc co cc0 cG cfv csn cxp cJ cphtpc cfv wbr
      rmanpush.1 rmanpush.3 rmanpush.4 cG cJ sconnpht syl3anc rmanpush.2
      phtpcco2 wph cF cc0 c1 cicc co cc0 cG cfv csn cxp ccom cc0 c1 cicc co
      cc0 cG cfv cF cfv csn cxp cc0 c1 cicc co cc0 cF cG ccom cfv csn cxp wph
      cF cJ cuni wfn cc0 cG cfv cJ cuni wcel cF cc0 c1 cicc co cc0 cG cfv csn
      cxp ccom cc0 c1 cicc co cc0 cG cfv cF cfv csn cxp wceq wph cJ cuni cK
      cuni cF wph cF cJ cK ccn co wcel cJ cuni cK cuni cF wf rmanpush.2 cF cJ
      cK cJ cuni cK cuni cJ cuni eqid cK cuni eqid cnf syl ffnd wph cc0 c1
      cicc co cJ cuni cc0 cG wph cG cii cJ ccn co wcel cc0 c1 cicc co cJ cuni
      cG wf rmanpush.3 cG cii cJ cc0 c1 cicc co cJ cuni iiuni cJ cuni eqid cnf
      syl cc0 cc0 c1 cicc co wcel wph 0elunit a1i ffvelcdmd cF cc0 c1 cicc co
      cJ cuni cc0 cG cfv fcoconst syl2anc wph cc0 cF cG ccom cfv csn cc0 cG
      cfv cF cfv csn cc0 c1 cicc co wph cc0 cF cG ccom cfv cc0 cG cfv cF cfv
      wph cc0 c1 cicc co cJ cuni cG wf cc0 cc0 c1 cicc co wcel cc0 cF cG ccom
      cfv cc0 cG cfv cF cfv wceq wph cG cii cJ ccn co wcel cc0 c1 cicc co cJ
      cuni cG wf rmanpush.3 cG cii cJ cc0 c1 cicc co cJ cuni iiuni cJ cuni
      eqid cnf syl cc0 cc0 c1 cicc co wcel wph 0elunit a1i cc0 c1 cicc co cJ
      cuni cc0 cF cG fvco3 syl2anc sneqd xpeq2d eqtr4d breqtrd $.
$}

${
  rmanloop.1 $e |- ( ph -> J e. SConn ) $.
  rmanloop.2 $e |- ( ph -> F e. ( J Homeo K ) ) $.
  rmanloop.3 $e |- ( ph -> G e. ( II Cn K ) ) $.
  rmanloop.4 $e |- ( ph -> ( G ` 0 ) = ( G ` 1 ) ) $.
  $( Pull a loop back by the inverse homeomorphism, contract it in the source,
    then push the homotopy forward. $)
  rmanloop $p |- ( ph -> G ( ~=ph ` K ) ( ( 0 [,] 1 ) X. { ( G ` 0 ) } ) ) $=
    wph cF cF ccnv cG ccom ccom cc0 c1 cicc co cc0 cF cF ccnv cG ccom ccom cfv
      csn cxp cK cphtpc cfv wbr cG cc0 c1 cicc co cc0 cG cfv csn cxp cK cphtpc
      cfv wbr wph cF cF ccnv cG ccom cJ cK rmanloop.1 wph cF cJ cK chmeo co
      wcel cF cJ cK ccn co wcel rmanloop.2 cF cJ cK hmeocn syl wph cG cii cK
      ccn co wcel cF ccnv cK cJ ccn co wcel cF ccnv cG ccom cii cJ ccn co wcel
      rmanloop.3 wph cF cJ cK chmeo co wcel cF ccnv cK cJ ccn co wcel
      rmanloop.2 cF cJ cK hmeocnvcn syl cG cF ccnv cii cK cJ cnco syl2anc wph
      cc0 cF ccnv cG ccom cfv c1 cG cfv cF ccnv cfv c1 cF ccnv cG ccom cfv wph
      cc0 cF ccnv cG ccom cfv cc0 cG cfv cF ccnv cfv c1 cG cfv cF ccnv cfv wph
      cc0 c1 cicc co cK cuni cG wf cc0 cc0 c1 cicc co wcel cc0 cF ccnv cG ccom
      cfv cc0 cG cfv cF ccnv cfv wceq wph cG cii cK ccn co wcel cc0 c1 cicc co
      cK cuni cG wf rmanloop.3 cG cii cK cc0 c1 cicc co cK cuni iiuni cK cuni
      eqid cnf syl cc0 cc0 c1 cicc co wcel wph 0elunit a1i cc0 c1 cicc co cK
      cuni cc0 cF ccnv cG fvco3 syl2anc wph cc0 cG cfv c1 cG cfv cF ccnv
      rmanloop.4 fveq2d eqtrd wph cc0 c1 cicc co cK cuni cG wf c1 cc0 c1 cicc
      co wcel c1 cF ccnv cG ccom cfv c1 cG cfv cF ccnv cfv wceq wph cG cii cK
      ccn co wcel cc0 c1 cicc co cK cuni cG wf rmanloop.3 cG cii cK cc0 c1
      cicc co cK cuni iiuni cK cuni eqid cnf syl c1 cc0 c1 cicc co wcel wph
      1elunit a1i cc0 c1 cicc co cK cuni c1 cF ccnv cG fvco3 syl2anc eqtr4d
      rmanpush wph cF cF ccnv cG ccom ccom cG cc0 c1 cicc co cc0 cF cF ccnv cG
      ccom ccom cfv csn cxp cc0 c1 cicc co cc0 cG cfv csn cxp cK cphtpc cfv
      wph cF cF ccnv cG ccom ccom cF cF ccnv ccom cG ccom cG cF cF ccnv cG
      coass wph cF cF ccnv ccom cG ccom cid cK cuni cres cG ccom cG wph cF cF
      ccnv ccom cid cK cuni cres cG wph cJ cuni cK cuni cF wf1o cF cF ccnv
      ccom cid cK cuni cres wceq wph cF cJ cK chmeo co wcel cJ cuni cK cuni cF
      wf1o rmanloop.2 cF cJ cK cJ cuni cK cuni cJ cuni eqid cK cuni eqid
      hmeof1o syl cJ cuni cK cuni cF f1ococnv2 syl coeq1d wph cc0 c1 cicc co
      cK cuni cG wf cid cK cuni cres cG ccom cG wceq wph cG cii cK ccn co wcel
      cc0 c1 cicc co cK cuni cG wf rmanloop.3 cG cii cK cc0 c1 cicc co cK cuni
      iiuni cK cuni eqid cnf syl cc0 c1 cicc co cK cuni cG fcoi2 syl eqtrd
      eqtr3id wph cc0 cF cF ccnv cG ccom ccom cfv csn cc0 cG cfv csn cc0 c1
      cicc co wph cc0 cF cF ccnv cG ccom ccom cfv cc0 cG cfv wph cc0 cF cF
      ccnv cG ccom ccom cG wph cF cF ccnv cG ccom ccom cF cF ccnv ccom cG ccom
      cG cF cF ccnv cG coass wph cF cF ccnv ccom cG ccom cid cK cuni cres cG
      ccom cG wph cF cF ccnv ccom cid cK cuni cres cG wph cJ cuni cK cuni cF
      wf1o cF cF ccnv ccom cid cK cuni cres wceq wph cF cJ cK chmeo co wcel cJ
      cuni cK cuni cF wf1o rmanloop.2 cF cJ cK cJ cuni cK cuni cJ cuni eqid cK
      cuni eqid hmeof1o syl cJ cuni cK cuni cF f1ococnv2 syl coeq1d wph cc0 c1
      cicc co cK cuni cG wf cid cK cuni cres cG ccom cG wceq wph cG cii cK ccn
      co wcel cc0 c1 cicc co cK cuni cG wf rmanloop.3 cG cii cK cc0 c1 cicc co
      cK cuni iiuni cK cuni eqid cnf syl cc0 c1 cicc co cK cuni cG fcoi2 syl
      eqtrd eqtr3id fveq1d sneqd xpeq2d breq12d mpbid $.
$}

${
  $d g ph $.
  $d g K $.
  $d g J $.
  $d g F $.
  rmanhmsc.1 $e |- ( ph -> J e. SConn ) $.
  rmanhmsc.2 $e |- ( ph -> F e. ( J Homeo K ) ) $.
  $( Simple connectivity is invariant under homeomorphism, including for empty
    spaces. $)
  rmanhmsc $p |- ( ph -> K e. SConn ) $=
    wph cK cpconn wcel cc0 vg cv cfv c1 vg cv cfv wceq vg cv cc0 c1 cicc co
      cc0 vg cv cfv csn cxp cK cphtpc cfv wbr wi vg cii cK ccn co wral wa cK
      csconn wcel wph cK cpconn wcel cc0 vg cv cfv c1 vg cv cfv wceq vg cv cc0
      c1 cicc co cc0 vg cv cfv csn cxp cK cphtpc cfv wbr wi vg cii cK ccn co
      wral wph cJ cpconn wcel cJ cuni cK cuni cF wfo cF cJ cK ccn co wcel cK
      cpconn wcel wph cJ csconn wcel cJ cpconn wcel rmanhmsc.1 cJ sconnpconn
      syl wph cJ cuni cK cuni cF wf1o cJ cuni cK cuni cF wfo wph cF cJ cK
      chmeo co wcel cJ cuni cK cuni cF wf1o rmanhmsc.2 cF cJ cK cJ cuni cK
      cuni cJ cuni eqid cK cuni eqid hmeof1o syl cJ cuni cK cuni cF f1ofo syl
      wph cF cJ cK chmeo co wcel cF cJ cK ccn co wcel rmanhmsc.2 cF cJ cK
      hmeocn syl cF cJ cK cJ cuni cK cuni cK cuni eqid cnpconn syl3anc wph cc0
      vg cv cfv c1 vg cv cfv wceq vg cv cc0 c1 cicc co cc0 vg cv cfv csn cxp
      cK cphtpc cfv wbr wi vg cii cK ccn co wph vg cv cii cK ccn co wcel wa
      cc0 vg cv cfv c1 vg cv cfv wceq vg cv cc0 c1 cicc co cc0 vg cv cfv csn
      cxp cK cphtpc cfv wbr wph vg cv cii cK ccn co wcel wa cc0 vg cv cfv c1
      vg cv cfv wceq wa cF vg cv cJ cK wph vg cv cii cK ccn co wcel wa cJ
      csconn wcel cc0 vg cv cfv c1 vg cv cfv wceq wph cJ csconn wcel vg cv cii
      cK ccn co wcel rmanhmsc.1 adantr adantr wph vg cv cii cK ccn co wcel wa
      cF cJ cK chmeo co wcel cc0 vg cv cfv c1 vg cv cfv wceq wph cF cJ cK
      chmeo co wcel vg cv cii cK ccn co wcel rmanhmsc.2 adantr adantr wph vg
      cv cii cK ccn co wcel wa vg cv cii cK ccn co wcel cc0 vg cv cfv c1 vg cv
      cfv wceq wph vg cv cii cK ccn co wcel simpr adantr wph vg cv cii cK ccn
      co wcel wa cc0 vg cv cfv c1 vg cv cfv wceq simpr rmanloop ex ralrimiva
      jca vg cK issconn sylibr $.
$}

${
  rmanbhsc.1 $e |- ( ph -> ( ( TopOpen ` CCfld ) |`t A ) e. SConn ) $.
  rmanbhsc.2 $e |- ( ph -> ( F : A -1-1-onto-> B /\ A C_ dom ( CC _D F ) /\ B
    C_ dom ( CC _D `' F ) ) ) $.
  $( A biholomorphic image of a simply connected complex domain is simply
    connected. $)
  rmanbhsc $p |- ( ph -> ( ( TopOpen ` CCfld ) |`t B ) e. SConn ) $=
    wph cF ccnfld ctopn cfv cA crest co ccnfld ctopn cfv cB crest co
      rmanbhsc.1 wph cA cB cF rmanbhsc.2 rmanbhhom rmanhmsc $.
$}

${
  $d f A $.
  $d f B $.
  $d f ph $.
  rmanbhes.1 $e |- ( ph -> ( ( TopOpen ` CCfld ) |`t A ) e. SConn ) $.
  rmanbhes.2 $e |- ( ph -> E. f ( f : A -1-1-onto-> B /\ A C_ dom ( CC _D f )
    /\ B C_ dom ( CC _D `' f ) ) ) $.
  $( Simple connectivity passes to a biholomorphically equivalent domain. $)
  rmanbhes $p |- ( ph -> ( ( TopOpen ` CCfld ) |`t B ) e. SConn ) $=
    wph cA cB vf cv wf1o cA cc vf cv cdv co cdm wss cB cc vf cv ccnv cdv co
      cdm wss w3a ccnfld ctopn cfv cB crest co csconn wcel vf rmanbhes.2 wph
      cA cB vf cv wf1o cA cc vf cv cdv co cdm wss cB cc vf cv ccnv cdv co cdm
      wss w3a wa cA cB vf cv wph ccnfld ctopn cfv cA crest co csconn wcel cA
      cB vf cv wf1o cA cc vf cv cdv co cdm wss cB cc vf cv ccnv cdv co cdm wss
      w3a rmanbhes.1 adantr wph cA cB vf cv wf1o cA cc vf cv cdv co cdm wss cB
      cc vf cv ccnv cdv co cdm wss w3a simpr rmanbhsc exlimddv $.
$}

${
  $d f A $.
  $d f B $.
  $d f ph $.
  $d x A $.
  $d x B $.
  $d x f $.
  $d x ph $.
  rmanbhne.1 $e |- ( ph -> A =/= (/) ) $.
  rmanbhne.2 $e |- ( ph -> E. f ( f : A -1-1-onto-> B /\ A C_ dom ( CC _D f )
    /\ B C_ dom ( CC _D `' f ) ) ) $.
  $( The image of a nonempty domain under a biholomorphism is nonempty. $)
  rmanbhne $p |- ( ph -> B =/= (/) ) $=
    wph cA cB vf cv wf1o cA cc vf cv cdv co cdm wss cB cc vf cv ccnv cdv co
      cdm wss w3a cB c0 wne vf rmanbhne.2 wph cA cB vf cv wf1o cA cc vf cv cdv
      co cdm wss cB cc vf cv ccnv cdv co cdm wss w3a wa cB c0 wne vx cA wph cA
      c0 wne cA cB vf cv wf1o cA cc vf cv cdv co cdm wss cB cc vf cv ccnv cdv
      co cdm wss w3a rmanbhne.1 adantr wph cA cB vf cv wf1o cA cc vf cv cdv co
      cdm wss cB cc vf cv ccnv cdv co cdm wss w3a wa vx cv cA wcel wa cB vx cv
      vf cv cfv wph cA cB vf cv wf1o cA cc vf cv cdv co cdm wss cB cc vf cv
      ccnv cdv co cdm wss w3a wa cA cB vx cv vf cv wph cA cB vf cv wf1o cA cc
      vf cv cdv co cdm wss cB cc vf cv ccnv cdv co cdm wss w3a wa cA cB vf cv
      wf1o cA cB vf cv wf wph cA cB vf cv wf1o cA cc vf cv cdv co cdm wss cB
      cc vf cv ccnv cdv co cdm wss w3a wa cA cB vf cv wf1o cA cc vf cv cdv co
      cdm wss cB cc vf cv ccnv cdv co cdm wss wph cA cB vf cv wf1o cA cc vf cv
      cdv co cdm wss cB cc vf cv ccnv cdv co cdm wss w3a simpr simp1d cA cB vf
      cv f1of syl ffvelcdmda ne0d n0limd exlimddv $.
$}

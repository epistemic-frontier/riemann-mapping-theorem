${
  rmexsinv.1 $e |- ( ph -> G : U --> X ) $.
  rmexsinv.2 $e |- ( ph -> ( F o. G ) = ( _I |` U ) ) $.
  $( Restriction to the range of a section is its inverse. $)
  rmexsinv $p |- ( ph -> ( F |` ran G ) = `' G ) $=
    wph cF cG crn cres cid cU cres cG ccnv ccom cG ccnv wph cG wfun cF cG ccom
      cid cU cres wceq cF cG crn cres cid cU cres cG ccnv ccom wceq wph cU cX
      cG rmexsinv.1 ffund rmexsinv.2 cF cG cid cU cres funcoeqres syl2anc wph
      cG crn cU cG ccnv wf cid cU cres cG ccnv ccom cG ccnv wceq wph cG crn cU
      cG ccnv wf1o cG crn cU cG ccnv wf wph cU cG crn cG wf1o cG crn cU cG
      ccnv wf1o wph cU cX cG wf1 cU cG crn cG wf1o wph cU cX cG wf cF cG ccom
      cid cU cres wceq cU cX cG wf1 rmexsinv.1 rmexsinv.2 cU cX cF cG fcof1
      syl2anc cU cX cG f1f1orn syl cU cG crn cG f1ocnv syl cG crn cU cG ccnv
      f1of syl cG crn cU cG ccnv fcoi2 syl eqtrd $.
  $( The inverse branch maps onto the whole base of the section. $)
  rmexsrn $p |- ( ph -> ran ( F |` ran G ) = U ) $=
    wph cF cG crn cres crn cG ccnv crn cU wph cF cG crn cres cG ccnv wph cU cF
      cG cX rmexsinv.1 rmexsinv.2 rmexsinv rneqd wph cG ccnv crn cG cdm cU cG
      rncnv wph cU cG wph cU cX cG rmexsinv.1 ffnd fndmd eqtrid eqtrd $.
$}

${
  rmexsres.1 $e |- ( ph -> F : X --> X ) $.
  $( Restrict a function to the preimage of a set. $)
  rmexsres $p |- ( ph -> ( F |` ( `' F " U ) ) : ( `' F " U ) --> U ) $=
    wph cX cX cF ccnv cU cima cU cF rmexsres.1 wph cX cX cF ccnv cU cima cF cF
      cU cnvimass rmexsres.1 fssdm wph cF cF ccnv cU cima cima cU cF crn cin
      cU wph cF wfun cF cF ccnv cU cima cima cU cF crn cin wceq wph cX cX cF
      rmexsres.1 ffund cU cF funimacnv syl cU cF crn inss1 eqsstrdi fssrescdmd
      $.
$}

${
  rmexsran.1 $e |- ( ph -> F : X --> X ) $.
  rmexsran.2 $e |- ( ph -> G : U --> X ) $.
  rmexsran.3 $e |- ( ph -> ( F o. G ) = ( _I |` U ) ) $.
  $( The image of a section is contained in the preimage of its domain. $)
  rmexsran $p |- ( ph -> ran G C_ ( `' F " U ) ) $=
    wph cF cG crn cima cU wss cG crn cF ccnv cU cima wss wph cF cG crn cima cU
      wph cF cG crn cima cF cG crn cres crn cU cF cG crn df-ima wph cU cF cG
      cX rmexsran.2 rmexsran.3 rmexsrn eqtrid eqimssd wph cF wfun cG crn cF
      cdm wss cF cG crn cima cU wss cG crn cF ccnv cU cima wss wb wph cX cX cF
      rmexsran.1 ffund wph cG crn cX cF cdm wph cU cX cG rmexsran.2 frnd wph
      cX cF wph cX cX cF rmexsran.1 ffnd fndmd sseqtrrd cG crn cU cF funimass3
      syl2anc mpbid $.
  $( The range of a section is the equalizer of the corresponding retraction
    and the inclusion. $)
  rmexseql $p |- ( ph -> ran G = dom ( ( G o. ( F |` ( `' F " U ) ) ) i^i ( _I
    |` ( `' F " U ) ) ) ) $=
    wph cG crn cG cF cF ccnv cU cima cres ccom cid cF ccnv cU cima cres cin
      cdm wph cG cF cF ccnv cU cima cres ccom cG crn cres cid cF ccnv cU cima
      cres cG crn cres wceq cG crn cG cF cF ccnv cU cima cres ccom cid cF ccnv
      cU cima cres cin cdm wss wph cG cF cF ccnv cU cima cres ccom cG crn cres
      cid cG crn cres cid cF ccnv cU cima cres cG crn cres wph cG cF cF ccnv
      cU cima cres ccom cG crn cres cG cG ccnv ccom cid cG crn cres wph cG cF
      cF ccnv cU cima cres ccom cG crn cres cG cF cF ccnv cU cima cres cG crn
      cres ccom cG cG ccnv ccom cG cF cF ccnv cU cima cres cG crn resco wph cF
      cF ccnv cU cima cres cG crn cres cG ccnv cG wph cF cF ccnv cU cima cres
      cG crn cres cF cG crn cres cG ccnv wph cG crn cF ccnv cU cima wss cF cF
      ccnv cU cima cres cG crn cres cF cG crn cres wceq wph cU cF cG cX
      rmexsran.1 rmexsran.2 rmexsran.3 rmexsran cF cG crn cF ccnv cU cima
      resabs1 syl wph cU cF cG cX rmexsran.2 rmexsran.3 rmexsinv eqtrd coeq2d
      eqtrid wph cG wfun cG cG ccnv ccom cid cG crn cres wceq wph cU cX cG
      rmexsran.2 ffund cG funcocnv2 syl eqtrd wph cG crn cF ccnv cU cima wss
      cid cF ccnv cU cima cres cG crn cres cid cG crn cres wceq wph cU cF cG
      cX rmexsran.1 rmexsran.2 rmexsran.3 rmexsran cid cG crn cF ccnv cU cima
      resabs1 syl eqtr4d wph cG cF cF ccnv cU cima cres ccom cF ccnv cU cima
      wfn cid cF ccnv cU cima cres cF ccnv cU cima wfn cG crn cF ccnv cU cima
      wss cG cF cF ccnv cU cima cres ccom cG crn cres cid cF ccnv cU cima cres
      cG crn cres wceq cG crn cG cF cF ccnv cU cima cres ccom cid cF ccnv cU
      cima cres cin cdm wss wb wph cF ccnv cU cima cX cG cF cF ccnv cU cima
      cres ccom wph cF ccnv cU cima cU cX cG cF cF ccnv cU cima cres
      rmexsran.2 wph cU cF cX rmexsran.1 rmexsres fcod ffnd cid cF ccnv cU
      cima cres cF ccnv cU cima wfn wph cF ccnv cU cima fnresi a1i wph cU cF
      cG cX rmexsran.1 rmexsran.2 rmexsran.3 rmexsran cF ccnv cU cima cG cF cF
      ccnv cU cima cres ccom cid cF ccnv cU cima cres cG crn fnreseql syl3anc
      mpbid cG cF cF ccnv cU cima cres ccom cid cF ccnv cU cima cres cin cdm
      cG crn wss wph cG cF cF ccnv cU cima cres ccom cid cF ccnv cU cima cres
      cin cdm cG cF cF ccnv cU cima cres ccom cfix cG crn cG cF cF ccnv cU
      cima cres ccom cid cF ccnv cU cima cres cin cdm cG cF cF ccnv cU cima
      cres ccom cid cin cdm cG cF cF ccnv cU cima cres ccom cfix cG cF cF ccnv
      cU cima cres ccom cid cF ccnv cU cima cres cin cG cF cF ccnv cU cima
      cres ccom cid cin wss cG cF cF ccnv cU cima cres ccom cid cF ccnv cU
      cima cres cin cdm cG cF cF ccnv cU cima cres ccom cid cin cdm wss cid cF
      ccnv cU cima cres cid wss cG cF cF ccnv cU cima cres ccom cid cF ccnv cU
      cima cres cin cG cF cF ccnv cU cima cres ccom cid cin wss cid cF ccnv cU
      cima resss cid cF ccnv cU cima cres cid cG cF cF ccnv cU cima cres ccom
      sslin ax-mp cG cF cF ccnv cU cima cres ccom cid cF ccnv cU cima cres cin
      cG cF cF ccnv cU cima cres ccom cid cin dmss ax-mp cG cF cF ccnv cU cima
      cres ccom df-fix sseqtrri cG cF cF ccnv cU cima cres ccom cfix cG cF cF
      ccnv cU cima cres ccom crn cG crn cG cF cF ccnv cU cima cres ccom
      fixssrn cG cF cF ccnv cU cima cres rncoss sstri sstri a1i eqssd $.
$}

${
  rmexcnres.1 $e |- ( ph -> J e. ( TopOn ` X ) ) $.
  rmexcnres.2 $e |- ( ph -> F e. ( J Cn J ) ) $.
  rmexcnres.3 $e |- ( ph -> A C_ X ) $.
  rmexcnres.4 $e |- ( ph -> B C_ X ) $.
  rmexcnres.5 $e |- ( ph -> ran ( F |` A ) C_ B ) $.
  $( Restrict both the domain and the codomain of a continuous self-map. $)
  rmexcnres $p |- ( ph -> ( F |` A ) e. ( ( J |`t A ) Cn ( J |`t B ) ) ) $=
    wph cF cA cres cJ cA crest co cJ ccn co wcel cF cA cres cJ cA crest co cJ
      cB crest co ccn co wcel wph cF cJ cJ ccn co wcel cA cJ cuni wss cF cA
      cres cJ cA crest co cJ ccn co wcel rmexcnres.2 wph cA cX cJ cuni
      rmexcnres.3 wph cJ cX ctopon cfv wcel cX cJ cuni wceq rmexcnres.1 cX cJ
      toponuni syl sseqtrd cA cF cJ cJ cJ cuni cJ cuni eqid cnrest syl2anc wph
      cJ cX ctopon cfv wcel cF cA cres crn cB wss cB cX wss cF cA cres cJ cA
      crest co cJ ccn co wcel cF cA cres cJ cA crest co cJ cB crest co ccn co
      wcel wb rmexcnres.1 rmexcnres.5 rmexcnres.4 cB cF cA cres cJ cA crest co
      cJ cX cnrest2 syl3anc mpbid $.
$}

${
  rmexshmeo.1 $e |- ( ph -> J e. ( TopOn ` X ) ) $.
  rmexshmeo.2 $e |- ( ph -> F e. ( J Cn J ) ) $.
  rmexshmeo.3 $e |- ( ph -> U e. J ) $.
  rmexshmeo.4 $e |- ( ph -> G e. ( ( J |`t U ) Cn J ) ) $.
  rmexshmeo.5 $e |- ( ph -> ( F o. G ) = ( _I |` U ) ) $.
  $( A continuous map is a homeomorphism from the range of a continuous
    section onto its domain. $)
  rmexshmeo $p |- ( ph -> ( F |` ran G ) e. ( ( J |`t ran G ) Homeo ( J |`t U
    ) ) ) $=
    wph cF cG crn cres cG ccnv cJ cG crn crest co cJ cU crest co chmeo co wph
      cU cF cG cX wph cJ cU crest co cU ctopon cfv wcel cJ cX ctopon cfv wcel
      cG cJ cU crest co cJ ccn co wcel cU cX cG wf wph cJ cX ctopon cfv wcel
      cU cX wss cJ cU crest co cU ctopon cfv wcel rmexshmeo.1 wph cJ cX ctopon
      cfv wcel cU cJ wcel cU cX wss rmexshmeo.1 rmexshmeo.3 cU cJ cX toponss
      syl2anc cU cJ cX resttopon syl2anc rmexshmeo.1 rmexshmeo.4 cG cJ cU
      crest co cJ cU cX cnf2 syl3anc rmexshmeo.5 rmexsinv wph cG cJ cU crest
      co cJ cG crn crest co chmeo co wcel cG ccnv cJ cG crn crest co cJ cU
      crest co chmeo co wcel wph cG cJ cU crest co cJ cG crn crest co ccn co
      wcel cG ccnv cJ cG crn crest co cJ cU crest co ccn co wcel cG cJ cU
      crest co cJ cG crn crest co chmeo co wcel wph cG cJ cU crest co cJ ccn
      co wcel cG cJ cU crest co cJ cG crn crest co ccn co wcel rmexshmeo.4 wph
      cJ cX ctopon cfv wcel cG crn cG crn wss cG crn cX wss cG cJ cU crest co
      cJ ccn co wcel cG cJ cU crest co cJ cG crn crest co ccn co wcel wb
      rmexshmeo.1 wph cG crn ssidd wph cU cX cG wph cJ cU crest co cU ctopon
      cfv wcel cJ cX ctopon cfv wcel cG cJ cU crest co cJ ccn co wcel cU cX cG
      wf wph cJ cX ctopon cfv wcel cU cX wss cJ cU crest co cU ctopon cfv wcel
      rmexshmeo.1 wph cJ cX ctopon cfv wcel cU cJ wcel cU cX wss rmexshmeo.1
      rmexshmeo.3 cU cJ cX toponss syl2anc cU cJ cX resttopon syl2anc
      rmexshmeo.1 rmexshmeo.4 cG cJ cU crest co cJ cU cX cnf2 syl3anc frnd cG
      crn cG cJ cU crest co cJ cX cnrest2 syl3anc mpbid wph cF cG crn cres cG
      ccnv cJ cG crn crest co cJ cU crest co ccn co wph cU cF cG cX wph cJ cU
      crest co cU ctopon cfv wcel cJ cX ctopon cfv wcel cG cJ cU crest co cJ
      ccn co wcel cU cX cG wf wph cJ cX ctopon cfv wcel cU cX wss cJ cU crest
      co cU ctopon cfv wcel rmexshmeo.1 wph cJ cX ctopon cfv wcel cU cJ wcel
      cU cX wss rmexshmeo.1 rmexshmeo.3 cU cJ cX toponss syl2anc cU cJ cX
      resttopon syl2anc rmexshmeo.1 rmexshmeo.4 cG cJ cU crest co cJ cU cX
      cnf2 syl3anc rmexshmeo.5 rmexsinv wph cG crn cU cF cJ cX rmexshmeo.1
      rmexshmeo.2 wph cU cX cG wph cJ cU crest co cU ctopon cfv wcel cJ cX
      ctopon cfv wcel cG cJ cU crest co cJ ccn co wcel cU cX cG wf wph cJ cX
      ctopon cfv wcel cU cX wss cJ cU crest co cU ctopon cfv wcel rmexshmeo.1
      wph cJ cX ctopon cfv wcel cU cJ wcel cU cX wss rmexshmeo.1 rmexshmeo.3
      cU cJ cX toponss syl2anc cU cJ cX resttopon syl2anc rmexshmeo.1
      rmexshmeo.4 cG cJ cU crest co cJ cU cX cnf2 syl3anc frnd wph cJ cX
      ctopon cfv wcel cU cJ wcel cU cX wss rmexshmeo.1 rmexshmeo.3 cU cJ cX
      toponss syl2anc wph cF cG crn cres crn cU wph cU cF cG cX wph cJ cU
      crest co cU ctopon cfv wcel cJ cX ctopon cfv wcel cG cJ cU crest co cJ
      ccn co wcel cU cX cG wf wph cJ cX ctopon cfv wcel cU cX wss cJ cU crest
      co cU ctopon cfv wcel rmexshmeo.1 wph cJ cX ctopon cfv wcel cU cJ wcel
      cU cX wss rmexshmeo.1 rmexshmeo.3 cU cJ cX toponss syl2anc cU cJ cX
      resttopon syl2anc rmexshmeo.1 rmexshmeo.4 cG cJ cU crest co cJ cU cX
      cnf2 syl3anc rmexshmeo.5 rmexsrn eqimssd rmexcnres eqeltrrd cG cJ cU
      crest co cJ cG crn crest co ishmeo sylanbrc cG cJ cU crest co cJ cG crn
      crest co hmeocnv syl eqeltrd $.
$}

${
  rmexscld.1 $e |- ( ph -> J e. ( TopOn ` X ) ) $.
  rmexscld.2 $e |- ( ph -> F e. ( J Cn J ) ) $.
  rmexscld.3 $e |- ( ph -> U e. J ) $.
  rmexscld.4 $e |- ( ph -> G e. ( ( J |`t U ) Cn J ) ) $.
  rmexscld.5 $e |- ( ph -> ( F o. G ) = ( _I |` U ) ) $.
  rmexscld.6 $e |- ( ph -> J e. Haus ) $.
  $( The range of a continuous section in a Hausdorff space is closed relative
    to the preimage of its domain. $)
  rmexscld $p |- ( ph -> ran G e. ( Clsd ` ( J |`t ( `' F " U ) ) ) ) $=
    wph cG crn cG cF cF ccnv cU cima cres ccom cid cF ccnv cU cima cres cin
      cdm cJ cF ccnv cU cima crest co ccld cfv wph cU cF cG cX wph cJ cX
      ctopon cfv wcel cJ cX ctopon cfv wcel cF cJ cJ ccn co wcel cX cX cF wf
      rmexscld.1 rmexscld.1 rmexscld.2 cF cJ cJ cX cX cnf2 syl3anc wph cJ cU
      crest co cU ctopon cfv wcel cJ cX ctopon cfv wcel cG cJ cU crest co cJ
      ccn co wcel cU cX cG wf wph cJ cX ctopon cfv wcel cU cX wss cJ cU crest
      co cU ctopon cfv wcel rmexscld.1 wph cJ cX ctopon cfv wcel cU cJ wcel cU
      cX wss rmexscld.1 rmexscld.3 cU cJ cX toponss syl2anc cU cJ cX resttopon
      syl2anc rmexscld.1 rmexscld.4 cG cJ cU crest co cJ cU cX cnf2 syl3anc
      rmexscld.5 rmexseql wph cG cF cF ccnv cU cima cres ccom cid cF ccnv cU
      cima cres cJ cF ccnv cU cima crest co cJ rmexscld.6 wph cF cF ccnv cU
      cima cres cJ cF ccnv cU cima crest co cJ cU crest co ccn co wcel cG cJ
      cU crest co cJ ccn co wcel cG cF cF ccnv cU cima cres ccom cJ cF ccnv cU
      cima crest co cJ ccn co wcel wph cF ccnv cU cima cU cF cJ cX rmexscld.1
      rmexscld.2 wph cX cX cF ccnv cU cima cF cF cU cnvimass wph cJ cX ctopon
      cfv wcel cJ cX ctopon cfv wcel cF cJ cJ ccn co wcel cX cX cF wf
      rmexscld.1 rmexscld.1 rmexscld.2 cF cJ cJ cX cX cnf2 syl3anc fssdm wph
      cJ cX ctopon cfv wcel cU cJ wcel cU cX wss rmexscld.1 rmexscld.3 cU cJ
      cX toponss syl2anc wph cF ccnv cU cima cU cF cF ccnv cU cima cres wph cU
      cF cX wph cJ cX ctopon cfv wcel cJ cX ctopon cfv wcel cF cJ cJ ccn co
      wcel cX cX cF wf rmexscld.1 rmexscld.1 rmexscld.2 cF cJ cJ cX cX cnf2
      syl3anc rmexsres frnd rmexcnres rmexscld.4 cF cF ccnv cU cima cres cG cJ
      cF ccnv cU cima crest co cJ cU crest co cJ cnco syl2anc wph cJ cF ccnv
      cU cima crest co cJ cF ccnv cU cima crest co ccn co cJ cF ccnv cU cima
      crest co cJ ccn co cid cF ccnv cU cima cres wph cJ ctop wcel cJ cF ccnv
      cU cima crest co cJ cF ccnv cU cima crest co ccn co cJ cF ccnv cU cima
      crest co cJ ccn co wss wph cJ cX ctopon cfv wcel cJ ctop wcel rmexscld.1
      cX cJ topontop syl cF ccnv cU cima cJ cF ccnv cU cima crest co cJ
      cnrest2r syl wph cJ cF ccnv cU cima crest co cF ccnv cU cima ctopon cfv
      wcel cid cF ccnv cU cima cres cJ cF ccnv cU cima crest co cJ cF ccnv cU
      cima crest co ccn co wcel wph cJ cX ctopon cfv wcel cF ccnv cU cima cX
      wss cJ cF ccnv cU cima crest co cF ccnv cU cima ctopon cfv wcel
      rmexscld.1 wph cX cX cF ccnv cU cima cF cF cU cnvimass wph cJ cX ctopon
      cfv wcel cJ cX ctopon cfv wcel cF cJ cJ ccn co wcel cX cX cF wf
      rmexscld.1 rmexscld.1 rmexscld.2 cF cJ cJ cX cX cnf2 syl3anc fssdm cF
      ccnv cU cima cJ cX resttopon syl2anc cJ cF ccnv cU cima crest co cF ccnv
      cU cima idcn syl sseldd hauseqlcld eqeltrd $.
  $( Delete the image of one continuous section from the preimage of an open
    set. $)
  rmexscmp $p |- ( ph -> ( ( `' F " U ) \ ran G ) e. J ) $=
    wph cJ cF ccnv cU cima crest co cJ cF ccnv cU cima cG crn cdif wph cF ccnv
      cU cima cJ wph cJ cX ctopon cfv wcel cJ ctop wcel rmexscld.1 cX cJ
      topontop syl wph cF cJ cJ ccn co wcel cU cJ wcel cF ccnv cU cima cJ wcel
      rmexscld.2 rmexscld.3 cU cF cJ cJ cnima syl2anc restopnssd wph cF ccnv
      cU cima cG crn cdif cJ cF ccnv cU cima crest co cuni cG crn cdif cJ cF
      ccnv cU cima crest co wph cF ccnv cU cima cJ cF ccnv cU cima crest co
      cuni cG crn wph cJ cF ccnv cU cima crest co cF ccnv cU cima ctopon cfv
      wcel cF ccnv cU cima cJ cF ccnv cU cima crest co cuni wceq wph cJ cX
      ctopon cfv wcel cF ccnv cU cima cX wss cJ cF ccnv cU cima crest co cF
      ccnv cU cima ctopon cfv wcel rmexscld.1 wph cX cX cF ccnv cU cima cF cF
      cU cnvimass wph cJ cX ctopon cfv wcel cJ cX ctopon cfv wcel cF cJ cJ ccn
      co wcel cX cX cF wf rmexscld.1 rmexscld.1 rmexscld.2 cF cJ cJ cX cX cnf2
      syl3anc fssdm cF ccnv cU cima cJ cX resttopon syl2anc cF ccnv cU cima cJ
      cF ccnv cU cima crest co toponuni syl difeq1d wph cG crn cJ cF ccnv cU
      cima crest co ccld cfv wcel cJ cF ccnv cU cima crest co cuni cG crn cdif
      cJ cF ccnv cU cima crest co wcel wph cU cF cG cJ cX rmexscld.1
      rmexscld.2 rmexscld.3 rmexscld.4 rmexscld.5 rmexscld.6 rmexscld cG crn
      cJ cF ccnv cU cima crest co cJ cF ccnv cU cima crest co cuni cJ cF ccnv
      cU cima crest co cuni eqid cldopn syl eqeltrd sseldd $.
  rmexsopn.1 $e |- ( ph -> ( A i^i ran G ) = (/) ) $.
  rmexsopn.2 $e |- ( ph -> ( A u. ran G ) = ( `' F " U ) ) $.
  $( For a two-sheeted decomposition over an open set, the sheet opposite a
    continuous section is open. $)
  rmexsopn $p |- ( ph -> A e. J ) $=
    wph cA cF ccnv cU cima cG crn cdif cJ wph cA cG crn cun cG crn cdif cA cF
      ccnv cU cima cG crn cdif wph cA cG crn cin c0 wceq cA cG crn cun cG crn
      cdif cA wceq rmexsopn.1 cA cG crn undif5 syl wph cA cG crn cun cF ccnv
      cU cima cG crn rmexsopn.2 difeq1d eqtr3d wph cU cF cG cJ cX rmexscld.1
      rmexscld.2 rmexscld.3 rmexscld.4 rmexscld.5 rmexscld.6 rmexscmp eqeltrd
      $.
$}

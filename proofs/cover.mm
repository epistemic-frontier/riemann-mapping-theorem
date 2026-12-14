${
  $d v A $.
  $d v B $.
  $d v ph $.
  rmexsep.1 $e |- ( ph -> ( A i^i B ) = (/) ) $.
  $( Disjoint sets give the two separation clauses for their unordered pair.
    $)
  rmexsep $p |- ( ph -> ( A. v e. ( { A , B } \ { A } ) ( A i^i v ) = (/) /\
    A. v e. ( { A , B } \ { B } ) ( B i^i v ) = (/) ) ) $=
    wph cA vv cv cin c0 wceq vv cA cB cpr cA csn cdif wral cB vv cv cin c0
      wceq vv cA cB cpr cB csn cdif wral wph cA vv cv cin c0 wceq vv cA cB cpr
      cA csn cdif wph vv cv cA cB cpr cA csn cdif wcel wa cA vv cv cin cA cB
      cin c0 wph vv cv cA cB cpr cA csn cdif wcel wa vv cv cB cA vv cv cA cB
      cpr cA csn cdif wcel vv cv cB wceq wph vv cv cA cB cpr cA csn cdif wcel
      vv cv cB csn wcel vv cv cB wceq cA cB cpr cA csn cdif cB csn vv cv cA cB
      difprsnss sseli vv cv cB elsni syl adantl ineq2d wph cA cB cin c0 wceq
      vv cv cA cB cpr cA csn cdif wcel rmexsep.1 adantr eqtrd ralrimiva wph cB
      vv cv cin c0 wceq vv cA cB cpr cB csn cdif wph vv cv cA cB cpr cB csn
      cdif wcel wa cB vv cv cin cB cA cin c0 wph vv cv cA cB cpr cB csn cdif
      wcel wa vv cv cA cB vv cv cA cB cpr cB csn cdif wcel vv cv cA wceq wph
      vv cv cA cB cpr cB csn cdif wcel vv cv cA csn wcel vv cv cA wceq cA cB
      cpr cB csn cdif cA csn vv cv cA cB cpr cB csn cdif cB cA cpr cB csn cdif
      cA csn cA cB cpr cB cA cpr cB csn cA cB prcom difeq1i cB cA difprsnss
      eqsstri sseli vv cv cA elsni syl adantl ineq2d wph cB cA cin c0 wceq vv
      cv cA cB cpr cB csn cdif wcel wph cB cA cin cA cB cin c0 cB cA incom
      rmexsep.1 eqtrid adantr eqtrd ralrimiva jca $.
$}

${
  $d u v $.
  $d u A $.
  $d u B $.
  $d u F $.
  $d u J $.
  $d u U $.
  $d v A $.
  $d v B $.
  $d v F $.
  $d v J $.
  $d v U $.
  $d v ph $.
  rmexsheets.1 $e |- ( ph -> A e. J ) $.
  rmexsheets.2 $e |- ( ph -> B e. J ) $.
  rmexsheets.3 $e |- ( ph -> ( A i^i B ) = (/) ) $.
  rmexsheets.4 $e |- ( ph -> ( F |` A ) e. ( ( J |`t A ) Homeo ( J |`t U ) ) )
    $.
  rmexsheets.5 $e |- ( ph -> ( F |` B ) e. ( ( J |`t B ) Homeo ( J |`t U ) ) )
    $.
  $( Every member of the pair is disjoint from the other members and is mapped
    homeomorphically onto the designated open set. $)
  rmexsheets $p |- ( ph -> A. u e. { A , B } ( A. v e. ( { A , B } \ { u } ) (
    u i^i v ) = (/) /\ ( F |` u ) e. ( ( J |`t u ) Homeo ( J |`t U ) ) ) ) $=
    wph vu cv vv cv cin c0 wceq vv cA cB cpr vu cv csn cdif wral cF vu cv cres
      cJ vu cv crest co cJ cU crest co chmeo co wcel wa vu cA cB cpr wral cA
      vv cv cin c0 wceq vv cA cB cpr cA csn cdif wral cF cA cres cJ cA crest
      co cJ cU crest co chmeo co wcel wa cB vv cv cin c0 wceq vv cA cB cpr cB
      csn cdif wral cF cB cres cJ cB crest co cJ cU crest co chmeo co wcel wa
      wa wph cA vv cv cin c0 wceq vv cA cB cpr cA csn cdif wral cF cA cres cJ
      cA crest co cJ cU crest co chmeo co wcel wa cB vv cv cin c0 wceq vv cA
      cB cpr cB csn cdif wral cF cB cres cJ cB crest co cJ cU crest co chmeo
      co wcel wa wph cA vv cv cin c0 wceq vv cA cB cpr cA csn cdif wral cF cA
      cres cJ cA crest co cJ cU crest co chmeo co wcel wph cA vv cv cin c0
      wceq vv cA cB cpr cA csn cdif wral cB vv cv cin c0 wceq vv cA cB cpr cB
      csn cdif wral wph vv cA cB rmexsheets.3 rmexsep simpld rmexsheets.4 jca
      wph cB vv cv cin c0 wceq vv cA cB cpr cB csn cdif wral cF cB cres cJ cB
      crest co cJ cU crest co chmeo co wcel wph cA vv cv cin c0 wceq vv cA cB
      cpr cA csn cdif wral cB vv cv cin c0 wceq vv cA cB cpr cB csn cdif wral
      wph vv cA cB rmexsheets.3 rmexsep simprd rmexsheets.5 jca jca wph cA cJ
      wcel cB cJ wcel vu cv vv cv cin c0 wceq vv cA cB cpr vu cv csn cdif wral
      cF vu cv cres cJ vu cv crest co cJ cU crest co chmeo co wcel wa vu cA cB
      cpr wral cA vv cv cin c0 wceq vv cA cB cpr cA csn cdif wral cF cA cres
      cJ cA crest co cJ cU crest co chmeo co wcel wa cB vv cv cin c0 wceq vv
      cA cB cpr cB csn cdif wral cF cB cres cJ cB crest co cJ cU crest co
      chmeo co wcel wa wa wb rmexsheets.1 rmexsheets.2 vu cv vv cv cin c0 wceq
      vv cA cB cpr vu cv csn cdif wral cF vu cv cres cJ vu cv crest co cJ cU
      crest co chmeo co wcel wa cA vv cv cin c0 wceq vv cA cB cpr cA csn cdif
      wral cF cA cres cJ cA crest co cJ cU crest co chmeo co wcel wa cB vv cv
      cin c0 wceq vv cA cB cpr cB csn cdif wral cF cB cres cJ cB crest co cJ
      cU crest co chmeo co wcel wa vu cA cB cJ cJ vu cv cA wceq vu cv vv cv
      cin c0 wceq vv cA cB cpr vu cv csn cdif wral cA vv cv cin c0 wceq vv cA
      cB cpr cA csn cdif wral cF vu cv cres cJ vu cv crest co cJ cU crest co
      chmeo co wcel cF cA cres cJ cA crest co cJ cU crest co chmeo co wcel vu
      cv cA wceq vu cv vv cv cin c0 wceq cA vv cv cin c0 wceq vv cA cB cpr vu
      cv csn cdif cA cB cpr cA csn cdif vu cv cA wceq vu cv csn cA csn cA cB
      cpr vu cv cA wceq vu cv cA vu cv cA wceq id sneqd difeq2d vu cv cA wceq
      vu cv vv cv cin cA vv cv cin c0 vu cv cA wceq vu cv cA vv cv vu cv cA
      wceq id ineq1d eqeq1d raleqbidv vu cv cA wceq cF vu cv cres cF cA cres
      cJ vu cv crest co cJ cU crest co chmeo co cJ cA crest co cJ cU crest co
      chmeo co vu cv cA wceq vu cv cA cF vu cv cA wceq id reseq2d vu cv cA
      wceq cJ vu cv crest co cJ cA crest co cJ cU crest co chmeo vu cv cA wceq
      vu cv cA cJ crest vu cv cA wceq id oveq2d oveq1d eleq12d anbi12d vu cv
      cB wceq vu cv vv cv cin c0 wceq vv cA cB cpr vu cv csn cdif wral cB vv
      cv cin c0 wceq vv cA cB cpr cB csn cdif wral cF vu cv cres cJ vu cv
      crest co cJ cU crest co chmeo co wcel cF cB cres cJ cB crest co cJ cU
      crest co chmeo co wcel vu cv cB wceq vu cv vv cv cin c0 wceq cB vv cv
      cin c0 wceq vv cA cB cpr vu cv csn cdif cA cB cpr cB csn cdif vu cv cB
      wceq vu cv csn cB csn cA cB cpr vu cv cB wceq vu cv cB vu cv cB wceq id
      sneqd difeq2d vu cv cB wceq vu cv vv cv cin cB vv cv cin c0 vu cv cB
      wceq vu cv cB vv cv vu cv cB wceq id ineq1d eqeq1d raleqbidv vu cv cB
      wceq cF vu cv cres cF cB cres cJ vu cv crest co cJ cU crest co chmeo co
      cJ cB crest co cJ cU crest co chmeo co vu cv cB wceq vu cv cB cF vu cv
      cB wceq id reseq2d vu cv cB wceq cJ vu cv crest co cJ cB crest co cJ cU
      crest co chmeo vu cv cB wceq vu cv cB cJ crest vu cv cB wceq id oveq2d
      oveq1d eleq12d anbi12d ralprg syl2anc mpbird $.
$}

${
  $d k s u v $.
  $d k J $.
  $d k F $.
  $d s J $.
  $d s F $.
  $d u J $.
  $d u F $.
  $d v J $.
  $d v F $.
  $d s A $.
  $d s B $.
  $d u A $.
  $d u B $.
  $d v A $.
  $d v B $.
  $d k U $.
  $d s U $.
  $d u U $.
  $d v U $.
  $d v ph $.
  rmexevencover.1 $e |- ( ph -> J e. Top ) $.
  rmexevencover.2 $e |- ( ph -> U e. J ) $.
  rmexevencover.3 $e |- ( ph -> A e. J ) $.
  rmexevencover.4 $e |- ( ph -> B e. J ) $.
  rmexevencover.5 $e |- ( ph -> ( A i^i B ) = (/) ) $.
  rmexevencover.6 $e |- ( ph -> ( A u. B ) = ( `' F " U ) ) $.
  rmexevencover.7 $e |- ( ph -> ( F |` A ) e. ( ( J |`t A ) Homeo ( J |`t U )
    ) ) $.
  rmexevencover.8 $e |- ( ph -> ( F |` B ) e. ( ( J |`t B ) Homeo ( J |`t U )
    ) ) $.
  $( A decomposition of the full preimage into two disjoint open sheets gives
    an evenly covered neighborhood. $)
  rmexevencover $p |- ( ph -> ( ( k e. J |-> { s e. ( ~P J \ { (/) } ) | ( U.
    s = ( `' F " k ) /\ A. u e. s ( A. v e. ( s \ { u } ) ( u i^i v ) = (/) /\
    ( F |` u ) e. ( ( J |`t u ) Homeo ( J |`t k ) ) ) ) } ) ` U ) =/= (/) ) $=
    wph cU vk cJ vs cv cuni cF ccnv vk cv cima wceq vu cv vv cv cin c0 wceq vv
      vs cv vu cv csn cdif wral cF vu cv cres cJ vu cv crest co cJ vk cv crest
      co chmeo co wcel wa vu vs cv wral wa vs cJ cpw c0 csn cdif crab cmpt cfv
      cA cB cpr wph cA cB cpr cU vk cJ vs cv cuni cF ccnv vk cv cima wceq vu
      cv vv cv cin c0 wceq vv vs cv vu cv csn cdif wral cF vu cv cres cJ vu cv
      crest co cJ vk cv crest co chmeo co wcel wa vu vs cv wral wa vs cJ cpw
      c0 csn cdif crab cmpt cfv wcel cU cJ wcel cA cB cpr cJ wss cA cB cpr c0
      wne wa cA cB cpr cuni cF ccnv cU cima wceq vu cv vv cv cin c0 wceq vv cA
      cB cpr vu cv csn cdif wral cF vu cv cres cJ vu cv crest co cJ cU crest
      co chmeo co wcel wa vu cA cB cpr wral wa w3a wph cU cJ wcel cA cB cpr cJ
      wss cA cB cpr c0 wne wa cA cB cpr cuni cF ccnv cU cima wceq vu cv vv cv
      cin c0 wceq vv cA cB cpr vu cv csn cdif wral cF vu cv cres cJ vu cv
      crest co cJ cU crest co chmeo co wcel wa vu cA cB cpr wral wa
      rmexevencover.2 wph cA cB cpr cJ wss cA cB cpr c0 wne wph cA cB cJ
      rmexevencover.3 rmexevencover.4 prssd wph cA cJ wcel cA cB cpr c0 wne
      rmexevencover.3 cA cB cJ prnzg syl jca wph cA cB cpr cuni cF ccnv cU
      cima wceq vu cv vv cv cin c0 wceq vv cA cB cpr vu cv csn cdif wral cF vu
      cv cres cJ vu cv crest co cJ cU crest co chmeo co wcel wa vu cA cB cpr
      wral wph cA cB cpr cuni cA cB cun cF ccnv cU cima wph cA cJ wcel cB cJ
      wcel cA cB cpr cuni cA cB cun wceq rmexevencover.3 rmexevencover.4 cA cB
      cJ cJ uniprg syl2anc rmexevencover.6 eqtrd wph vv vu cA cB cU cF cJ
      rmexevencover.3 rmexevencover.4 rmexevencover.5 rmexevencover.7
      rmexevencover.8 rmexsheets jca 3jca wph cJ ctop wcel cA cB cpr cU vk cJ
      vs cv cuni cF ccnv vk cv cima wceq vu cv vv cv cin c0 wceq vv vs cv vu
      cv csn cdif wral cF vu cv cres cJ vu cv crest co cJ vk cv crest co chmeo
      co wcel wa vu vs cv wral wa vs cJ cpw c0 csn cdif crab cmpt cfv wcel cU
      cJ wcel cA cB cpr cJ wss cA cB cpr c0 wne wa cA cB cpr cuni cF ccnv cU
      cima wceq vu cv vv cv cin c0 wceq vv cA cB cpr vu cv csn cdif wral cF vu
      cv cres cJ vu cv crest co cJ cU crest co chmeo co wcel wa vu cA cB cpr
      wral wa w3a wb rmexevencover.1 vv vu cJ vk cJ vs cv cuni cF ccnv vk cv
      cima wceq vu cv vv cv cin c0 wceq vv vs cv vu cv csn cdif wral cF vu cv
      cres cJ vu cv crest co cJ vk cv crest co chmeo co wcel wa vu vs cv wral
      wa vs cJ cpw c0 csn cdif crab cmpt cA cB cpr cU vk cF cJ ctop vs vk cJ
      vs cv cuni cF ccnv vk cv cima wceq vu cv vv cv cin c0 wceq vv vs cv vu
      cv csn cdif wral cF vu cv cres cJ vu cv crest co cJ vk cv crest co chmeo
      co wcel wa vu vs cv wral wa vs cJ cpw c0 csn cdif crab cmpt eqid cvmsval
      syl mpbird ne0d $.
$}

${
  $d x k s u v $.
  $d k J $.
  $d k F $.
  $d s J $.
  $d s F $.
  $d u J $.
  $d u F $.
  $d v J $.
  $d v F $.
  $d s A $.
  $d s B $.
  $d u A $.
  $d u B $.
  $d v A $.
  $d v B $.
  $d k U $.
  $d s U $.
  $d u U $.
  $d v U $.
  $d v ph $.
  $d v X $.
  $d x X $.
  $d x J $.
  $d x F $.
  $d x ph $.
  rmexcover.1 $e |- ( ph -> J e. ( TopOn ` X ) ) $.
  rmexcover.2 $e |- ( ph -> F e. ( J Cn J ) ) $.
  rmexcover.3 $e |- ( ( ph /\ x e. X ) -> U e. J ) $.
  rmexcover.4 $e |- ( ( ph /\ x e. X ) -> x e. U ) $.
  rmexcover.5 $e |- ( ( ph /\ x e. X ) -> A e. J ) $.
  rmexcover.6 $e |- ( ( ph /\ x e. X ) -> B e. J ) $.
  rmexcover.7 $e |- ( ( ph /\ x e. X ) -> ( A i^i B ) = (/) ) $.
  rmexcover.8 $e |- ( ( ph /\ x e. X ) -> ( A u. B ) = ( `' F " U ) ) $.
  rmexcover.9 $e |- ( ( ph /\ x e. X ) -> ( F |` A ) e. ( ( J |`t A ) Homeo (
    J |`t U ) ) ) $.
  rmexcover.10 $e |- ( ( ph /\ x e. X ) -> ( F |` B ) e. ( ( J |`t B ) Homeo (
    J |`t U ) ) ) $.
  $( A continuous self-map is a covering if each point admits an open
    neighborhood whose full preimage splits into two disjoint open sheets,
    each mapped homeomorphically onto that neighborhood. The neighborhoods and
    both sheets may depend on the point. $)
  rmexcover $p |- ( ph -> F e. ( J CovMap J ) ) $=
    wph cJ ctop wcel cJ ctop wcel cF cJ cJ ccn co wcel w3a vx cv vk cv wcel vk
      cv vk cJ vs cv cuni cF ccnv vk cv cima wceq vu cv vv cv cin c0 wceq vv
      vs cv vu cv csn cdif wral cF vu cv cres cJ vu cv crest co cJ vk cv crest
      co chmeo co wcel wa vu vs cv wral wa vs cJ cpw c0 csn cdif crab cmpt cfv
      c0 wne wa vk cJ wrex vx cJ cuni wral wa cF cJ cJ ccvm co wcel wph cJ
      ctop wcel cJ ctop wcel cF cJ cJ ccn co wcel w3a vx cv vk cv wcel vk cv
      vk cJ vs cv cuni cF ccnv vk cv cima wceq vu cv vv cv cin c0 wceq vv vs
      cv vu cv csn cdif wral cF vu cv cres cJ vu cv crest co cJ vk cv crest co
      chmeo co wcel wa vu vs cv wral wa vs cJ cpw c0 csn cdif crab cmpt cfv c0
      wne wa vk cJ wrex vx cJ cuni wral wph cJ ctop wcel cJ ctop wcel cF cJ cJ
      ccn co wcel wph cJ cX ctopon cfv wcel cJ ctop wcel rmexcover.1 cX cJ
      topontop syl wph cJ cX ctopon cfv wcel cJ ctop wcel rmexcover.1 cX cJ
      topontop syl rmexcover.2 3jca wph vx cv vk cv wcel vk cv vk cJ vs cv
      cuni cF ccnv vk cv cima wceq vu cv vv cv cin c0 wceq vv vs cv vu cv csn
      cdif wral cF vu cv cres cJ vu cv crest co cJ vk cv crest co chmeo co
      wcel wa vu vs cv wral wa vs cJ cpw c0 csn cdif crab cmpt cfv c0 wne wa
      vk cJ wrex vx cX wral vx cv vk cv wcel vk cv vk cJ vs cv cuni cF ccnv vk
      cv cima wceq vu cv vv cv cin c0 wceq vv vs cv vu cv csn cdif wral cF vu
      cv cres cJ vu cv crest co cJ vk cv crest co chmeo co wcel wa vu vs cv
      wral wa vs cJ cpw c0 csn cdif crab cmpt cfv c0 wne wa vk cJ wrex vx cJ
      cuni wral wph vx cv vk cv wcel vk cv vk cJ vs cv cuni cF ccnv vk cv cima
      wceq vu cv vv cv cin c0 wceq vv vs cv vu cv csn cdif wral cF vu cv cres
      cJ vu cv crest co cJ vk cv crest co chmeo co wcel wa vu vs cv wral wa vs
      cJ cpw c0 csn cdif crab cmpt cfv c0 wne wa vk cJ wrex vx cX wph vx cv cX
      wcel wa cU cJ wcel vx cv cU wcel cU vk cJ vs cv cuni cF ccnv vk cv cima
      wceq vu cv vv cv cin c0 wceq vv vs cv vu cv csn cdif wral cF vu cv cres
      cJ vu cv crest co cJ vk cv crest co chmeo co wcel wa vu vs cv wral wa vs
      cJ cpw c0 csn cdif crab cmpt cfv c0 wne wa wa vx cv vk cv wcel vk cv vk
      cJ vs cv cuni cF ccnv vk cv cima wceq vu cv vv cv cin c0 wceq vv vs cv
      vu cv csn cdif wral cF vu cv cres cJ vu cv crest co cJ vk cv crest co
      chmeo co wcel wa vu vs cv wral wa vs cJ cpw c0 csn cdif crab cmpt cfv c0
      wne wa vk cJ wrex wph vx cv cX wcel wa cU cJ wcel vx cv cU wcel cU vk cJ
      vs cv cuni cF ccnv vk cv cima wceq vu cv vv cv cin c0 wceq vv vs cv vu
      cv csn cdif wral cF vu cv cres cJ vu cv crest co cJ vk cv crest co chmeo
      co wcel wa vu vs cv wral wa vs cJ cpw c0 csn cdif crab cmpt cfv c0 wne
      wa rmexcover.3 wph vx cv cX wcel wa vx cv cU wcel cU vk cJ vs cv cuni cF
      ccnv vk cv cima wceq vu cv vv cv cin c0 wceq vv vs cv vu cv csn cdif
      wral cF vu cv cres cJ vu cv crest co cJ vk cv crest co chmeo co wcel wa
      vu vs cv wral wa vs cJ cpw c0 csn cdif crab cmpt cfv c0 wne rmexcover.4
      wph vx cv cX wcel wa vv vu cA cB cU vk cF cJ vs wph cJ ctop wcel vx cv
      cX wcel wph cJ cX ctopon cfv wcel cJ ctop wcel rmexcover.1 cX cJ
      topontop syl adantr rmexcover.3 rmexcover.5 rmexcover.6 rmexcover.7
      rmexcover.8 rmexcover.9 rmexcover.10 rmexevencover jca jca vx cv vk cv
      wcel vk cv vk cJ vs cv cuni cF ccnv vk cv cima wceq vu cv vv cv cin c0
      wceq vv vs cv vu cv csn cdif wral cF vu cv cres cJ vu cv crest co cJ vk
      cv crest co chmeo co wcel wa vu vs cv wral wa vs cJ cpw c0 csn cdif crab
      cmpt cfv c0 wne wa vx cv cU wcel cU vk cJ vs cv cuni cF ccnv vk cv cima
      wceq vu cv vv cv cin c0 wceq vv vs cv vu cv csn cdif wral cF vu cv cres
      cJ vu cv crest co cJ vk cv crest co chmeo co wcel wa vu vs cv wral wa vs
      cJ cpw c0 csn cdif crab cmpt cfv c0 wne wa vk cU cJ vx cv cU wcel cU vk
      cJ vs cv cuni cF ccnv vk cv cima wceq vu cv vv cv cin c0 wceq vv vs cv
      vu cv csn cdif wral cF vu cv cres cJ vu cv crest co cJ vk cv crest co
      chmeo co wcel wa vu vs cv wral wa vs cJ cpw c0 csn cdif crab cmpt cfv c0
      wne vk vx cv cU wcel vk nfv vk cU vk cJ vs cv cuni cF ccnv vk cv cima
      wceq vu cv vv cv cin c0 wceq vv vs cv vu cv csn cdif wral cF vu cv cres
      cJ vu cv crest co cJ vk cv crest co chmeo co wcel wa vu vs cv wral wa vs
      cJ cpw c0 csn cdif crab cmpt cfv c0 vk cU vk cJ vs cv cuni cF ccnv vk cv
      cima wceq vu cv vv cv cin c0 wceq vv vs cv vu cv csn cdif wral cF vu cv
      cres cJ vu cv crest co cJ vk cv crest co chmeo co wcel wa vu vs cv wral
      wa vs cJ cpw c0 csn cdif crab cmpt vk cJ vs cv cuni cF ccnv vk cv cima
      wceq vu cv vv cv cin c0 wceq vv vs cv vu cv csn cdif wral cF vu cv cres
      cJ vu cv crest co cJ vk cv crest co chmeo co wcel wa vu vs cv wral wa vs
      cJ cpw c0 csn cdif crab nfmpt1 vk cU nfcv nffv vk c0 nfcv nfne nfan vk
      cv cU wceq vx cv vk cv wcel vx cv cU wcel vk cv vk cJ vs cv cuni cF ccnv
      vk cv cima wceq vu cv vv cv cin c0 wceq vv vs cv vu cv csn cdif wral cF
      vu cv cres cJ vu cv crest co cJ vk cv crest co chmeo co wcel wa vu vs cv
      wral wa vs cJ cpw c0 csn cdif crab cmpt cfv c0 wne cU vk cJ vs cv cuni
      cF ccnv vk cv cima wceq vu cv vv cv cin c0 wceq vv vs cv vu cv csn cdif
      wral cF vu cv cres cJ vu cv crest co cJ vk cv crest co chmeo co wcel wa
      vu vs cv wral wa vs cJ cpw c0 csn cdif crab cmpt cfv c0 wne vk cv cU
      wceq vk cv cU vx cv vk cv cU wceq id eleq2d vk cv cU wceq vk cv vk cJ vs
      cv cuni cF ccnv vk cv cima wceq vu cv vv cv cin c0 wceq vv vs cv vu cv
      csn cdif wral cF vu cv cres cJ vu cv crest co cJ vk cv crest co chmeo co
      wcel wa vu vs cv wral wa vs cJ cpw c0 csn cdif crab cmpt cfv cU vk cJ vs
      cv cuni cF ccnv vk cv cima wceq vu cv vv cv cin c0 wceq vv vs cv vu cv
      csn cdif wral cF vu cv cres cJ vu cv crest co cJ vk cv crest co chmeo co
      wcel wa vu vs cv wral wa vs cJ cpw c0 csn cdif crab cmpt cfv c0 vk cv cU
      wceq vk cv cU vk cJ vs cv cuni cF ccnv vk cv cima wceq vu cv vv cv cin
      c0 wceq vv vs cv vu cv csn cdif wral cF vu cv cres cJ vu cv crest co cJ
      vk cv crest co chmeo co wcel wa vu vs cv wral wa vs cJ cpw c0 csn cdif
      crab cmpt vk cv cU wceq id fveq2d neeq1d anbi12d rspce syl ralrimiva wph
      cX cJ cuni wceq vx cv vk cv wcel vk cv vk cJ vs cv cuni cF ccnv vk cv
      cima wceq vu cv vv cv cin c0 wceq vv vs cv vu cv csn cdif wral cF vu cv
      cres cJ vu cv crest co cJ vk cv crest co chmeo co wcel wa vu vs cv wral
      wa vs cJ cpw c0 csn cdif crab cmpt cfv c0 wne wa vk cJ wrex vx cX wral
      vx cv vk cv wcel vk cv vk cJ vs cv cuni cF ccnv vk cv cima wceq vu cv vv
      cv cin c0 wceq vv vs cv vu cv csn cdif wral cF vu cv cres cJ vu cv crest
      co cJ vk cv crest co chmeo co wcel wa vu vs cv wral wa vs cJ cpw c0 csn
      cdif crab cmpt cfv c0 wne wa vk cJ wrex vx cJ cuni wral wb wph cJ cX
      ctopon cfv wcel cX cJ cuni wceq rmexcover.1 cX cJ toponuni syl vx cv vk
      cv wcel vk cv vk cJ vs cv cuni cF ccnv vk cv cima wceq vu cv vv cv cin
      c0 wceq vv vs cv vu cv csn cdif wral cF vu cv cres cJ vu cv crest co cJ
      vk cv crest co chmeo co wcel wa vu vs cv wral wa vs cJ cpw c0 csn cdif
      crab cmpt cfv c0 wne wa vk cJ wrex vx cX cJ cuni raleq syl mpbid jca vx
      vv vu cJ vk cJ vs cv cuni cF ccnv vk cv cima wceq vu cv vv cv cin c0
      wceq vv vs cv vu cv csn cdif wral cF vu cv cres cJ vu cv crest co cJ vk
      cv crest co chmeo co wcel wa vu vs cv wral wa vs cJ cpw c0 csn cdif crab
      cmpt vk cF cJ cJ cuni vs vk cJ vs cv cuni cF ccnv vk cv cima wceq vu cv
      vv cv cin c0 wceq vv vs cv vu cv csn cdif wral cF vu cv cres cJ vu cv
      crest co cJ vk cv crest co chmeo co wcel wa vu vs cv wral wa vs cJ cpw
      c0 csn cdif crab cmpt eqid cJ cuni eqid iscvm sylibr $.
$}

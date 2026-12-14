${
  $d b m $.
  $d b A $.
  $d b K $.
  $d b L $.
  $d m A $.
  $d m K $.
  $d m L $.
  rmbleuse.1 $e |- ( ph -> A. b e. ~P A ( ( ( TopOpen ` CCfld ) |`t b ) e.
    Comp -> ( m e. NN |-> ( ( L ` m ) |` b ) ) e. dom ( ~~>u ` b ) ) ) $.
  rmbleuse.2 $e |- ( ph -> K e. ~P A ) $.
  rmbleuse.3 $e |- ( ph -> ( ( TopOpen ` CCfld ) |`t K ) e. Comp ) $.
  $( Specialize membership in the domain of the uniform limit relation at a
    compact subset. $)
  rmbleuse $p |- ( ph -> ( m e. NN |-> ( ( L ` m ) |` K ) ) e. dom ( ~~>u ` K
    ) ) $=
    wph ccnfld ctopn cfv cK crest co ccmp wcel vm cn vm cv cL cfv cK cres cmpt
      cK culm cfv cdm wcel rmbleuse.3 wph ccnfld ctopn cfv vb cv crest co ccmp
      wcel vm cn vm cv cL cfv vb cv cres cmpt vb cv culm cfv cdm wcel wi
      ccnfld ctopn cfv cK crest co ccmp wcel vm cn vm cv cL cfv cK cres cmpt
      cK culm cfv cdm wcel wi vb cA cpw cK vb cv cK wceq ccnfld ctopn cfv vb
      cv crest co ccmp wcel ccnfld ctopn cfv cK crest co ccmp wcel vm cn vm cv
      cL cfv vb cv cres cmpt vb cv culm cfv cdm wcel vm cn vm cv cL cfv cK
      cres cmpt cK culm cfv cdm wcel vb cv cK wceq ccnfld ctopn cfv vb cv
      crest co ccnfld ctopn cfv cK crest co ccmp vb cv cK ccnfld ctopn cfv
      crest oveq2 eleq1d vb cv cK wceq vm cn vm cv cL cfv vb cv cres cmpt vm
      cn vm cv cL cfv cK cres cmpt vb cv culm cfv cdm cK culm cfv cdm vb cv cK
      wceq vm cn vm cv cL cfv vb cv cres vm cv cL cfv cK cres vb cv cK vm cv
      cL cfv reseq2 mpteq2dv vb cv cK wceq vb cv culm cfv cK culm cfv vb cv cK
      culm fveq2 dmeqd eleq12d imbi12d rmbleuse.1 rmbleuse.2 rspcdva mpd $.
$}

${
  rmbleuk.1 $e |- ( ph -> ( m e. NN |-> ( ( L ` m ) |` K ) ) e. dom ( ~~>u ` K
    ) ) $.
  $( Uniform convergence to the canonical limit of the restricted sequence. $)
  rmbleuk $p |- ( ph -> ( m e. NN |-> ( ( L ` m ) |` K ) ) ( ~~>u ` K ) ( (
    ~~>u ` K ) ` ( m e. NN |-> ( ( L ` m ) |` K ) ) ) ) $=
    wph vm cn vm cv cL cfv cK cres cmpt cK culm cfv cdm wcel vm cn vm cv cL
      cfv cK cres cmpt vm cn vm cv cL cfv cK cres cmpt cK culm cfv cfv cK culm
      cfv wbr rmbleuk.1 cK vm cn vm cv cL cfv cK cres cmpt ulmdm sylib $.
  $( The canonical uniform limit has complex values on the subset. $)
  rmbleukf $p |- ( ph -> ( ( ~~>u ` K ) ` ( m e. NN |-> ( ( L ` m ) |` K ) ) )
    : K --> CC ) $=
    wph vm cn vm cv cL cfv cK cres cmpt vm cn vm cv cL cfv cK cres cmpt cK
      culm cfv cfv cK culm cfv wbr cK cc vm cn vm cv cL cfv cK cres cmpt cK
      culm cfv cfv wf wph vm cK cL rmbleuk.1 rmbleuk cK vm cn vm cv cL cfv cK
      cres cmpt vm cn vm cv cL cfv cK cres cmpt cK culm cfv cfv ulmcl syl $.
$}

${
  $d m K $.
  $d m L $.
  $d n L $.
  $d n X $.
  rmblepx.1 $e |- ( ph -> ( m e. NN |-> ( ( L ` m ) |` K ) ) e. dom ( ~~>u ` K
    ) ) $.
  rmblepx.2 $e |- ( ph -> X e. K ) $.
  $( Every compact uniform limit agrees pointwise with the canonical limit of
    the original sequence of values. $)
  rmblepx $p |- ( ph -> ( ~~> ` ( n e. NN |-> ( ( L ` n ) ` X ) ) ) = ( ( (
    ~~>u ` K ) ` ( m e. NN |-> ( ( L ` m ) |` K ) ) ) ` X ) ) $=
    wph vn cn cX vn cv cL cfv cfv cmpt vn cn cX vn cv cL cfv cfv cmpt cli cfv
      cli wbr vn cn cX vn cv cL cfv cfv cmpt cX vm cn vm cv cL cfv cK cres
      cmpt cK culm cfv cfv cfv cli wbr vn cn cX vn cv cL cfv cfv cmpt cli cfv
      cX vm cn vm cv cL cfv cK cres cmpt cK culm cfv cfv cfv wceq wph vn cn cX
      vn cv cL cfv cfv cmpt cli cdm wcel vn cn cX vn cv cL cfv cfv cmpt vn cn
      cX vn cv cL cfv cfv cmpt cli cfv cli wbr wph vn cn cX vn cv cL cfv cfv
      cmpt cX vm cn vm cv cL cfv cK cres cmpt cK culm cfv cfv cfv cli wbr vn
      cn cX vn cv cL cfv cfv cmpt cli cdm wcel wph vm vn vm cn vm cv cL cfv cK
      cres cmpt cK culm cfv cfv cK cL cX wph vm cn vm cv cL cfv cK cres cmpt
      vm cn vm cv cL cfv cK cres cmpt cK culm cfv cfv cK cres cK culm cfv wbr
      vm cn vm cv cL cfv cK cres cmpt vm cn vm cv cL cfv cK cres cmpt cK culm
      cfv cfv cK culm cfv wbr wph vm cK cL rmblepx.1 rmbleuk wph vm cn vm cv
      cL cfv cK cres cmpt cK culm cfv cfv cK cres vm cn vm cv cL cfv cK cres
      cmpt cK culm cfv cfv vm cn vm cv cL cfv cK cres cmpt cK culm cfv wph vm
      cn vm cv cL cfv cK cres cmpt cK culm cfv cfv cK wfn vm cn vm cv cL cfv
      cK cres cmpt cK culm cfv cfv cK cres vm cn vm cv cL cfv cK cres cmpt cK
      culm cfv cfv wceq wph cK cc vm cn vm cv cL cfv cK cres cmpt cK culm cfv
      cfv wph vm cK cL rmblepx.1 rmbleukf ffnd cK vm cn vm cv cL cfv cK cres
      cmpt cK culm cfv cfv fnresdm syl breq2d mpbird rmblepx.2 rmbllmupt vn cn
      cX vn cv cL cfv cfv cmpt cX vm cn vm cv cL cfv cK cres cmpt cK culm cfv
      cfv cfv cli climrel releldmi syl vn cn cX vn cv cL cfv cfv cmpt climdm
      sylib wph vm vn vm cn vm cv cL cfv cK cres cmpt cK culm cfv cfv cK cL cX
      wph vm cn vm cv cL cfv cK cres cmpt vm cn vm cv cL cfv cK cres cmpt cK
      culm cfv cfv cK cres cK culm cfv wbr vm cn vm cv cL cfv cK cres cmpt vm
      cn vm cv cL cfv cK cres cmpt cK culm cfv cfv cK culm cfv wbr wph vm cK
      cL rmblepx.1 rmbleuk wph vm cn vm cv cL cfv cK cres cmpt cK culm cfv cfv
      cK cres vm cn vm cv cL cfv cK cres cmpt cK culm cfv cfv vm cn vm cv cL
      cfv cK cres cmpt cK culm cfv wph vm cn vm cv cL cfv cK cres cmpt cK culm
      cfv cfv cK wfn vm cn vm cv cL cfv cK cres cmpt cK culm cfv cfv cK cres
      vm cn vm cv cL cfv cK cres cmpt cK culm cfv cfv wceq wph cK cc vm cn vm
      cv cL cfv cK cres cmpt cK culm cfv cfv wph vm cK cL rmblepx.1 rmbleukf
      ffnd cK vm cn vm cv cL cfv cK cres cmpt cK culm cfv cfv fnresdm syl
      breq2d mpbird rmblepx.2 rmbllmupt vn cn cX vn cv cL cfv cfv cmpt cli cfv
      cX vm cn vm cv cL cfv cK cres cmpt cK culm cfv cfv cfv vn cn cX vn cv cL
      cfv cfv cmpt climuni syl2anc $.
$}

${
  $d m n b $.
  $d m L $.
  $d m A $.
  $d m X $.
  $d n L $.
  $d n A $.
  $d n X $.
  $d b L $.
  $d b A $.
  $d b X $.
  rmblecx.1 $e |- ( ph -> A. b e. ~P A ( ( ( TopOpen ` CCfld ) |`t b ) e. Comp
    -> ( m e. NN |-> ( ( L ` m ) |` b ) ) e. dom ( ~~>u ` b ) ) ) $.
  rmblecx.2 $e |- ( ph -> X e. A ) $.
  $( Use the singleton compact set to obtain a complex limit value at each
    point of the source. $)
  rmblecx $p |- ( ph -> ( ~~> ` ( n e. NN |-> ( ( L ` n ) ` X ) ) ) e. CC ) $=
    wph vn cn cX vn cv cL cfv cfv cmpt cli cfv cX vm cn vm cv cL cfv cX csn
      cres cmpt cX csn culm cfv cfv cfv cc wph vm vn cX csn cL cX wph cA vm cX
      csn cL vb rmblecx.1 wph cX csn cA cvv cX csn cvv wcel wph cX snex a1i
      wph cX cA rmblecx.2 snssd elpwd ccnfld ctopn cfv cX csn crest co ccmp
      wcel wph cX rmbllmsn a1i rmbleuse wph cX cA wcel cX cX csn wcel
      rmblecx.2 cX cA snidg syl rmblepx wph cX csn cc cX vm cn vm cv cL cfv cX
      csn cres cmpt cX csn culm cfv cfv wph vm cX csn cL wph cA vm cX csn cL
      vb rmblecx.1 wph cX csn cA cvv cX csn cvv wcel wph cX snex a1i wph cX cA
      rmblecx.2 snssd elpwd ccnfld ctopn cfv cX csn crest co ccmp wcel wph cX
      rmbllmsn a1i rmbleuse rmbleukf wph cX cA wcel cX cX csn wcel rmblecx.2
      cX cA snidg syl ffvelcdmd eqeltrd $.
$}

${
  $d j b m n $.
  $d j A $.
  $d j L $.
  $d b A $.
  $d b L $.
  $d m A $.
  $d m L $.
  $d n A $.
  $d n L $.
  $( The function obtained by taking pointwise limits maps the whole source
    into the complex numbers. $)
  rmblepf $p |- ( A. b e. ~P A ( ( ( TopOpen ` CCfld ) |`t b ) e. Comp -> ( m
    e. NN |-> ( ( L ` m ) |` b ) ) e. dom ( ~~>u ` b ) ) -> ( j e. A |-> ( ~~>
    ` ( n e. NN |-> ( ( L ` n ) ` j ) ) ) ) : A --> CC ) $=
    ccnfld ctopn cfv vb cv crest co ccmp wcel vm cn vm cv cL cfv vb cv cres
      cmpt vb cv culm cfv cdm wcel wi vb cA cpw wral vj cA vn cn vj cv vn cv
      cL cfv cfv cmpt cli cfv cc ccnfld ctopn cfv vb cv crest co ccmp wcel vm
      cn vm cv cL cfv vb cv cres cmpt vb cv culm cfv cdm wcel wi vb cA cpw
      wral vj cv cA wcel wa cA vm vn cL vj cv vb ccnfld ctopn cfv vb cv crest
      co ccmp wcel vm cn vm cv cL cfv vb cv cres cmpt vb cv culm cfv cdm wcel
      wi vb cA cpw wral vj cv cA wcel simpl ccnfld ctopn cfv vb cv crest co
      ccmp wcel vm cn vm cv cL cfv vb cv cres cmpt vb cv culm cfv cdm wcel wi
      vb cA cpw wral vj cv cA wcel simpr rmblecx fmpttd $.
$}

${
  $d j n $.
  $d j X $.
  $d j L $.
  $d j A $.
  $d n X $.
  $d n L $.
  $d n A $.
  $( Evaluation of the pointwise limit function. $)
  rmblepe $p |- ( X e. A -> ( ( j e. A |-> ( ~~> ` ( n e. NN |-> ( ( L ` n ) `
    j ) ) ) ) ` X ) = ( ~~> ` ( n e. NN |-> ( ( L ` n ) ` X ) ) ) ) $=
    vj cX vn cn vj cv vn cv cL cfv cfv cmpt cli cfv vn cn cX vn cv cL cfv cfv
      cmpt cli cfv cA vj cA vn cn vj cv vn cv cL cfv cfv cmpt cli cfv cmpt vj
      cv cX wceq vn cn vj cv vn cv cL cfv cfv cmpt vn cn cX vn cv cL cfv cfv
      cmpt cli vj cv cX wceq vn cn vj cv vn cv cL cfv cfv cX vn cv cL cfv cfv
      vj cv cX vn cv cL cfv fveq2 mpteq2dv fveq2d vj cA vn cn vj cv vn cv cL
      cfv cfv cmpt cli cfv cmpt eqid vn cn cX vn cv cL cfv cfv cmpt cli fvex
      fvmpt $.
$}

${
  $d j m n a $.
  $d j A $.
  $d j K $.
  $d j L $.
  $d m A $.
  $d m K $.
  $d m L $.
  $d n A $.
  $d n K $.
  $d n L $.
  $d a A $.
  $d a K $.
  $d a L $.
  $d a ph $.
  rmblepatch.1 $e |- ( ph -> ( j e. A |-> ( ~~> ` ( n e. NN |-> ( ( L ` n ) `
    j ) ) ) ) : A --> CC ) $.
  rmblepatch.2 $e |- ( ph -> K C_ A ) $.
  rmblepatch.3 $e |- ( ph -> ( m e. NN |-> ( ( L ` m ) |` K ) ) e. dom ( ~~>u
    ` K ) ) $.
  $( The restriction of the pointwise limit to a compact set equals the
    canonical uniform limit there. $)
  rmblepatch $p |- ( ph -> ( m e. NN |-> ( ( L ` m ) |` K ) ) ( ~~>u ` K ) ( (
    j e. A |-> ( ~~> ` ( n e. NN |-> ( ( L ` n ) ` j ) ) ) ) |` K ) ) $=
    wph vm cn vm cv cL cfv cK cres cmpt vj cA vn cn vj cv vn cv cL cfv cfv
      cmpt cli cfv cmpt cK cres cK culm cfv wbr vm cn vm cv cL cfv cK cres
      cmpt vm cn vm cv cL cfv cK cres cmpt cK culm cfv cfv cK culm cfv wbr wph
      vm cK cL rmblepatch.3 rmbleuk wph vj cA vn cn vj cv vn cv cL cfv cfv
      cmpt cli cfv cmpt cK cres vm cn vm cv cL cfv cK cres cmpt cK culm cfv
      cfv vm cn vm cv cL cfv cK cres cmpt cK culm cfv wph va cK vj cA vn cn vj
      cv vn cv cL cfv cfv cmpt cli cfv cmpt cK cres vm cn vm cv cL cfv cK cres
      cmpt cK culm cfv cfv wph cK cc vj cA vn cn vj cv vn cv cL cfv cfv cmpt
      cli cfv cmpt cK cres wph cA cc cK vj cA vn cn vj cv vn cv cL cfv cfv
      cmpt cli cfv cmpt rmblepatch.1 rmblepatch.2 fssresd ffnd wph cK cc vm cn
      vm cv cL cfv cK cres cmpt cK culm cfv cfv wph vm cK cL rmblepatch.3
      rmbleukf ffnd wph va cv cK wcel wa va cv vj cA vn cn vj cv vn cv cL cfv
      cfv cmpt cli cfv cmpt cK cres cfv vn cn va cv vn cv cL cfv cfv cmpt cli
      cfv va cv vm cn vm cv cL cfv cK cres cmpt cK culm cfv cfv cfv wph va cv
      cK wcel wa va cv vj cA vn cn vj cv vn cv cL cfv cfv cmpt cli cfv cmpt cK
      cres cfv va cv vj cA vn cn vj cv vn cv cL cfv cfv cmpt cli cfv cmpt cfv
      vn cn va cv vn cv cL cfv cfv cmpt cli cfv wph va cv cK wcel wa va cv cK
      vj cA vn cn vj cv vn cv cL cfv cfv cmpt cli cfv cmpt wph va cv cK wcel
      simpr fvresd wph va cv cK wcel wa va cv cA wcel va cv vj cA vn cn vj cv
      vn cv cL cfv cfv cmpt cli cfv cmpt cfv vn cn va cv vn cv cL cfv cfv cmpt
      cli cfv wceq wph va cv cK wcel wa cK cA va cv wph cK cA wss va cv cK
      wcel rmblepatch.2 adantr wph va cv cK wcel simpr sseldd cA vj vn cL va
      cv rmblepe syl eqtrd wph va cv cK wcel wa vm vn cK cL va cv wph vm cn vm
      cv cL cfv cK cres cmpt cK culm cfv cdm wcel va cv cK wcel rmblepatch.3
      adantr wph va cv cK wcel simpr rmblepx eqtrd eqfnfvd breq2d mpbird $.
$}

${
  $d j b m n a $.
  $d j A $.
  $d j L $.
  $d b A $.
  $d b L $.
  $d m A $.
  $d m L $.
  $d n A $.
  $d n L $.
  $d a A $.
  $d a L $.
  $d a ph $.
  rmblepu.1 $e |- ( ph -> A. b e. ~P A ( ( ( TopOpen ` CCfld ) |`t b ) e. Comp
    -> ( m e. NN |-> ( ( L ` m ) |` b ) ) e. dom ( ~~>u ` b ) ) ) $.
  $( Uniform convergence on compact subsets to the canonical pointwise limit.
    $)
  rmblepu $p |- ( ph -> A. b e. ~P A ( ( ( TopOpen ` CCfld ) |`t b ) e. Comp
    -> ( m e. NN |-> ( ( L ` m ) |` b ) ) ( ~~>u ` b ) ( ( j e. A |-> ( ~~> `
    ( n e. NN |-> ( ( L ` n ) ` j ) ) ) ) |` b ) ) ) $=
    wph ccnfld ctopn cfv va cv crest co ccmp wcel vm cn vm cv cL cfv va cv
      cres cmpt vj cA vn cn vj cv vn cv cL cfv cfv cmpt cli cfv cmpt va cv
      cres va cv culm cfv wbr wi va cA cpw wral ccnfld ctopn cfv vb cv crest
      co ccmp wcel vm cn vm cv cL cfv vb cv cres cmpt vj cA vn cn vj cv vn cv
      cL cfv cfv cmpt cli cfv cmpt vb cv cres vb cv culm cfv wbr wi vb cA cpw
      wral wph ccnfld ctopn cfv va cv crest co ccmp wcel vm cn vm cv cL cfv va
      cv cres cmpt vj cA vn cn vj cv vn cv cL cfv cfv cmpt cli cfv cmpt va cv
      cres va cv culm cfv wbr wi va cA cpw wph va cv cA cpw wcel wa ccnfld
      ctopn cfv va cv crest co ccmp wcel vm cn vm cv cL cfv va cv cres cmpt vj
      cA vn cn vj cv vn cv cL cfv cfv cmpt cli cfv cmpt va cv cres va cv culm
      cfv wbr wph va cv cA cpw wcel wa ccnfld ctopn cfv va cv crest co ccmp
      wcel wa cA vj vm vn va cv cL wph va cv cA cpw wcel wa cA cc vj cA vn cn
      vj cv vn cv cL cfv cfv cmpt cli cfv cmpt wf ccnfld ctopn cfv va cv crest
      co ccmp wcel wph cA cc vj cA vn cn vj cv vn cv cL cfv cfv cmpt cli cfv
      cmpt wf va cv cA cpw wcel wph ccnfld ctopn cfv vb cv crest co ccmp wcel
      vm cn vm cv cL cfv vb cv cres cmpt vb cv culm cfv cdm wcel wi vb cA cpw
      wral cA cc vj cA vn cn vj cv vn cv cL cfv cfv cmpt cli cfv cmpt wf
      rmblepu.1 cA vj vm vn cL vb rmblepf syl adantr adantr wph va cv cA cpw
      wcel wa ccnfld ctopn cfv va cv crest co ccmp wcel wa va cv cA wph va cv
      cA cpw wcel wa va cv cA cpw wcel ccnfld ctopn cfv va cv crest co ccmp
      wcel wph va cv cA cpw wcel simpr adantr elpwid wph va cv cA cpw wcel wa
      ccnfld ctopn cfv va cv crest co ccmp wcel wa cA vm va cv cL vb wph va cv
      cA cpw wcel wa ccnfld ctopn cfv vb cv crest co ccmp wcel vm cn vm cv cL
      cfv vb cv cres cmpt vb cv culm cfv cdm wcel wi vb cA cpw wral ccnfld
      ctopn cfv va cv crest co ccmp wcel wph ccnfld ctopn cfv vb cv crest co
      ccmp wcel vm cn vm cv cL cfv vb cv cres cmpt vb cv culm cfv cdm wcel wi
      vb cA cpw wral va cv cA cpw wcel rmblepu.1 adantr adantr wph va cv cA
      cpw wcel wa va cv cA cpw wcel ccnfld ctopn cfv va cv crest co ccmp wcel
      wph va cv cA cpw wcel simpr adantr wph va cv cA cpw wcel wa ccnfld ctopn
      cfv va cv crest co ccmp wcel simpr rmbleuse rmblepatch ex ralrimiva
      ccnfld ctopn cfv va cv crest co ccmp wcel vm cn vm cv cL cfv va cv cres
      cmpt vj cA vn cn vj cv vn cv cL cfv cfv cmpt cli cfv cmpt va cv cres va
      cv culm cfv wbr wi ccnfld ctopn cfv vb cv crest co ccmp wcel vm cn vm cv
      cL cfv vb cv cres cmpt vj cA vn cn vj cv vn cv cL cfv cfv cmpt cli cfv
      cmpt vb cv cres vb cv culm cfv wbr wi va vb cA cpw va cv vb cv wceq
      ccnfld ctopn cfv va cv crest co ccmp wcel ccnfld ctopn cfv vb cv crest
      co ccmp wcel vm cn vm cv cL cfv va cv cres cmpt vj cA vn cn vj cv vn cv
      cL cfv cfv cmpt cli cfv cmpt va cv cres va cv culm cfv wbr vm cn vm cv
      cL cfv vb cv cres cmpt vj cA vn cn vj cv vn cv cL cfv cfv cmpt cli cfv
      cmpt vb cv cres vb cv culm cfv wbr va cv vb cv wceq ccnfld ctopn cfv va
      cv crest co ccnfld ctopn cfv vb cv crest co ccmp va cv vb cv ccnfld
      ctopn cfv crest oveq2 eleq1d va cv vb cv wceq vm cn vm cv cL cfv va cv
      cres cmpt vm cn vm cv cL cfv vb cv cres cmpt vj cA vn cn vj cv vn cv cL
      cfv cfv cmpt cli cfv cmpt va cv cres vj cA vn cn vj cv vn cv cL cfv cfv
      cmpt cli cfv cmpt vb cv cres va cv culm cfv vb cv culm cfv va cv vb cv
      wceq vm cn vm cv cL cfv va cv cres vm cv cL cfv vb cv cres va cv vb cv
      vm cv cL cfv reseq2 mpteq2dv va cv vb cv culm fveq2 va cv vb cv vj cA vn
      cn vj cv vn cv cL cfv cfv cmpt cli cfv cmpt reseq2 breq123d imbi12d
      cbvralv sylib $.
$}

${
  $d s b m $.
  $d s A $.
  $d s G $.
  $d s L $.
  $d b A $.
  $d b G $.
  $d b L $.
  $d m A $.
  $d m G $.
  $d m L $.
  rmblew.1 $e |- ( ph -> A C_ CC ) $.
  rmblew.2 $e |- ( ph -> G : A --> CC ) $.
  rmblew.3 $e |- ( ph -> A. b e. ~P A ( ( ( TopOpen ` CCfld ) |`t b ) e. Comp
    -> ( m e. NN |-> ( ( L ` m ) |` b ) ) ( ~~>u ` b ) ( G |` b ) ) ) $.
  $( Introduce the canonical limit as a witness in the space of complex-valued
    maps. $)
  rmblew $p |- ( ph -> E. s e. ( CC ^m A ) A. b e. ~P A ( ( ( TopOpen ` CCfld
    ) |`t b ) e. Comp -> ( m e. NN |-> ( ( L ` m ) |` b ) ) ( ~~>u ` b ) ( s
    |` b ) ) ) $=
    wph ccnfld ctopn cfv vb cv crest co ccmp wcel vm cn vm cv cL cfv vb cv
      cres cmpt vs cv vb cv cres vb cv culm cfv wbr wi vb cA cpw wral ccnfld
      ctopn cfv vb cv crest co ccmp wcel vm cn vm cv cL cfv vb cv cres cmpt cG
      vb cv cres vb cv culm cfv wbr wi vb cA cpw wral vs cG cc cA cmap co vs
      cv cG wceq ccnfld ctopn cfv vb cv crest co ccmp wcel vm cn vm cv cL cfv
      vb cv cres cmpt vs cv vb cv cres vb cv culm cfv wbr wi ccnfld ctopn cfv
      vb cv crest co ccmp wcel vm cn vm cv cL cfv vb cv cres cmpt cG vb cv
      cres vb cv culm cfv wbr wi vb cA cpw vs cv cG wceq vm cn vm cv cL cfv vb
      cv cres cmpt vs cv vb cv cres vb cv culm cfv wbr vm cn vm cv cL cfv vb
      cv cres cmpt cG vb cv cres vb cv culm cfv wbr ccnfld ctopn cfv vb cv
      crest co ccmp wcel vs cv cG wceq vs cv vb cv cres cG vb cv cres vm cn vm
      cv cL cfv vb cv cres cmpt vb cv culm cfv vs cv cG vb cv reseq1 breq2d
      imbi2d ralbidv wph cc cA cG cvv cvv cc cvv wcel wph cnex a1i wph cA cc
      cvv cc cvv wcel wph cnex a1i rmblew.1 ssexd rmblew.2 elmapdd rmblew.3
      rspcedvdw $.
$}

${
  $d q e u y i r n m x j b s $.
  $d q A $.
  $d q L $.
  $d q D $.
  $d e A $.
  $d e L $.
  $d e D $.
  $d u A $.
  $d u L $.
  $d u D $.
  $d y A $.
  $d y L $.
  $d y D $.
  $d i A $.
  $d i L $.
  $d i D $.
  $d r A $.
  $d r L $.
  $d r D $.
  $d n A $.
  $d n L $.
  $d n D $.
  $d m A $.
  $d m L $.
  $d m D $.
  $d x A $.
  $d x L $.
  $d x D $.
  $d j A $.
  $d j L $.
  $d j D $.
  $d b A $.
  $d b L $.
  $d b D $.
  $d s A $.
  $d s L $.
  $d s D $.
  rmblefinish.1 $e |- ( ph -> A C_ CC ) $.
  rmblefinish.2 $e |- ( ph -> D C_ A ) $.
  rmblefinish.3 $e |- ( ph -> ( ( cls ` ( ( TopOpen ` CCfld ) |`t A ) ) ` D )
    = A ) $.
  rmblefinish.4 $e |- ( ph -> L : NN --> { r e. ( ( 0 ( ball ` ( abs o. - ) )
    1 ) ^m A ) | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } ) $.
  rmblefinish.5 $e |- ( ph -> A. q e. A A. e e. RR+ E. u e. ( TopOpen ` CCfld
    ) ( q e. u /\ A. y e. ( u i^i A ) A. i e. NN ( abs ` ( ( ( L ` i ) ` y ) -
    ( ( L ` i ) ` q ) ) ) < e ) ) $.
  rmblefinish.6 $e |- ( ph -> A. x e. D ( n e. NN |-> ( ( L ` n ) ` x ) ) e.
    dom ~~> ) $.
  $( The limit function obtained from dense pointwise convergence and local
    equicontinuity is complex-valued. $)
  rmblef $p |- ( ph -> ( j e. A |-> ( ~~> ` ( n e. NN |-> ( ( L ` n ) ` j ) )
    ) ) : A --> CC ) $=
    wph ccnfld ctopn cfv vb cv crest co ccmp wcel vm cn vm cv cL cfv vb cv
      cres cmpt vb cv culm cfv cdm wcel wi vb cA cpw wral cA cc vj cA vn cn vj
      cv vn cv cL cfv cfv cmpt cli cfv cmpt wf wph vx vy vu cA cD ve vi vm vn
      cL vr vq vb rmblefinish.1 rmblefinish.2 rmblefinish.3 rmblefinish.4
      rmblefinish.5 rmblefinish.6 rmbleqcu cA vj vm vn cL vb rmblepf syl $.
  $( An equicontinuous sequence converging pointwise on a dense subset
    converges uniformly on all compact subsets. $)
  rmbleu $p |- ( ph -> A. b e. ~P A ( ( ( TopOpen ` CCfld ) |`t b ) e. Comp ->
    ( m e. NN |-> ( ( L ` m ) |` b ) ) ( ~~>u ` b ) ( ( j e. A |-> ( ~~> ` ( n
    e. NN |-> ( ( L ` n ) ` j ) ) ) ) |` b ) ) ) $=
    wph cA vj vm vn cL vb wph vx vy vu cA cD ve vi vm vn cL vr vq vb
      rmblefinish.1 rmblefinish.2 rmblefinish.3 rmblefinish.4 rmblefinish.5
      rmblefinish.6 rmbleqcu rmblepu $.
  $( Existence of a complex-valued compact limit from dense convergence and
    equicontinuity, without any assumption on the regularity of the limit. $)
  rmbleex $p |- ( ph -> E. s e. ( CC ^m A ) A. b e. ~P A ( ( ( TopOpen ` CCfld
    ) |`t b ) e. Comp -> ( m e. NN |-> ( ( L ` m ) |` b ) ) ( ~~>u ` b ) ( s
    |` b ) ) ) $=
    wph cA vm vj cA vn cn vj cv vn cv cL cfv cfv cmpt cli cfv cmpt cL vs vb
      rmblefinish.1 wph vx vy vu cA cD ve vi vj vn cL vr vq rmblefinish.1
      rmblefinish.2 rmblefinish.3 rmblefinish.4 rmblefinish.5 rmblefinish.6
      rmblef wph vx vy vu cA cD ve vi vj vm vn cL vr vq vb rmblefinish.1
      rmblefinish.2 rmblefinish.3 rmblefinish.4 rmblefinish.5 rmblefinish.6
      rmbleu rmblew $.
$}

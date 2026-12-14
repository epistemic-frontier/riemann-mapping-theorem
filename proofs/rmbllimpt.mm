${
  $( The restriction of the complex topology to a singleton is finite and
    compact. $)
  rmbllmsn $p |- ( ( TopOpen ` CCfld ) |`t { X } ) e. Comp $=
    ccnfld ctopn cfv cX csn crest co ctop cfn cin wcel ccnfld ctopn cfv cX csn
      crest co ccmp wcel ccnfld ctopn cfv cX csn crest co ctop cfn ccnfld
      ctopn cfv ctop wcel cX csn cvv wcel ccnfld ctopn cfv cX csn crest co
      ctop wcel ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtop cX snex cX csn
      ccnfld ctopn cfv cvv resttop mp2an cX csn cpw cfn wcel ccnfld ctopn cfv
      cX csn crest co cX csn cpw wss ccnfld ctopn cfv cX csn crest co cfn wcel
      cX csn cfn wcel cX csn cpw cfn wcel cX snfi cX csn pwfi mpbi cX csn
      ccnfld ctopn cfv restsspw cX csn cpw ccnfld ctopn cfv cX csn crest co
      ssfi mp2an elini ccnfld ctopn cfv cX csn crest co fincmp ax-mp $.
$}

${
  $d k n $.
  $d k m $.
  $d k ph $.
  $d k X $.
  $d k L $.
  $d k G $.
  $d k K $.
  $d m K $.
  $d m L $.
  $d n X $.
  $d n L $.
  rmbllmupt.1 $e |- ( ph -> ( m e. NN |-> ( ( L ` m ) |` K ) ) ( ~~>u ` K ) (
    G |` K ) ) $.
  rmbllmupt.2 $e |- ( ph -> X e. K ) $.
  $( Uniform convergence of the restrictions implies convergence of values at
    each point of the set. $)
  rmbllmupt $p |- ( ph -> ( n e. NN |-> ( ( L ` n ) ` X ) ) ~~> ( G ` X ) ) $=
    wph vn cn cX vn cv cL cfv cfv cmpt cX cG cK cres cfv cli wbr vn cn cX vn
      cv cL cfv cfv cmpt cX cG cfv cli wbr wph cX cK vk vm cn vm cv cL cfv cK
      cres cmpt cG cK cres vn cn cX vn cv cL cfv cfv cmpt c1 cvv cn nnuz c1 cz
      wcel wph 1z a1i wph vm cn vm cv cL cfv cK cres cmpt cn wfn vm cn vm cv
      cL cfv cK cres cmpt cG cK cres cK culm cfv wbr cn cc cK cmap co vm cn vm
      cv cL cfv cK cres cmpt wf wph cn cvv vm cn vm cv cL cfv cK cres cmpt cn
      cvv vm cn vm cv cL cfv cK cres cmpt wf wph vm cn cvv vm cv cL cfv cK
      cres vm cn vm cv cL cfv cK cres cmpt vm cn vm cv cL cfv cK cres cmpt
      eqid vm cv cL cfv cK cres cvv wcel vm cv cn wcel vm cv cL cfv cK vm cv
      cL fvex resex a1i fmpti a1i ffnd rmbllmupt.1 cK vm cn vm cv cL cfv cK
      cres cmpt cG cK cres cn ulmf2 syl2anc rmbllmupt.2 vn cn cX vn cv cL cfv
      cfv cmpt cvv wcel wph vn cn cX vn cv cL cfv cfv nnex mptex a1i wph vk cv
      cn wcel wa cX vk cv vm cn vm cv cL cfv cK cres cmpt cfv cfv cX vk cv cL
      cfv cfv vk cv vn cn cX vn cv cL cfv cfv cmpt cfv wph vk cv cn wcel wa cX
      vk cv vm cn vm cv cL cfv cK cres cmpt cfv cfv cX vk cv cL cfv cK cres
      cfv cX vk cv cL cfv cfv wph vk cv cn wcel wa cX vk cv vm cn vm cv cL cfv
      cK cres cmpt cfv vk cv cL cfv cK cres vk cv cn wcel vk cv vm cn vm cv cL
      cfv cK cres cmpt cfv vk cv cL cfv cK cres wceq wph vm vk cv vm cv cL cfv
      cK cres vk cv cL cfv cK cres cn vm cn vm cv cL cfv cK cres cmpt vm cv vk
      cv wceq vm cv cL cfv vk cv cL cfv cK vm cv vk cv cL fveq2 reseq1d vm cn
      vm cv cL cfv cK cres cmpt eqid vk cv cL cfv cK vk cv cL fvex resex fvmpt
      adantl fveq1d wph vk cv cn wcel wa cX cK vk cv cL cfv wph cX cK wcel vk
      cv cn wcel rmbllmupt.2 adantr fvresd eqtrd vk cv cn wcel vk cv vn cn cX
      vn cv cL cfv cfv cmpt cfv cX vk cv cL cfv cfv wceq wph vn vk cv cX vn cv
      cL cfv cfv cX vk cv cL cfv cfv cn vn cn cX vn cv cL cfv cfv cmpt vn cv
      vk cv wceq cX vn cv cL cfv vk cv cL cfv vn cv vk cv cL fveq2 fveq1d vn
      cn cX vn cv cL cfv cfv cmpt eqid cX vk cv cL cfv fvex fvmpt adantl
      eqtr4d rmbllmupt.1 ulmclm wph cX cG cK cres cfv cX cG cfv vn cn cX vn cv
      cL cfv cfv cmpt cli wph cX cK cG rmbllmupt.2 fvresd breq2d mpbid $.
$}

${
  $d x b j m n $.
  $d x ph $.
  $d x B $.
  $d x L $.
  $d x G $.
  $d b B $.
  $d b L $.
  $d b G $.
  $d n L $.
  $d m L $.
  $d j B $.
  $d j L $.
  $d j G $.
  rmbllimpt.1 $e |- ( ph -> A. b e. ~P B ( ( ( TopOpen ` CCfld ) |`t b ) e.
    Comp -> ( m e. NN |-> ( ( L ` m ) |` b ) ) ( ~~>u ` b ) ( G |` b ) ) ) $.
  $( Convergence on every compact subset implies pointwise convergence. Apply
    uniform convergence on each singleton. $)
  rmbllimpt $p |- ( ph -> A. j e. B ( n e. NN |-> ( ( L ` n ) ` j ) ) ~~> ( G
    ` j ) ) $=
    wph vn cn vx cv vn cv cL cfv cfv cmpt vx cv cG cfv cli wbr vx cB wral vn
      cn vj cv vn cv cL cfv cfv cmpt vj cv cG cfv cli wbr vj cB wral wph vn cn
      vx cv vn cv cL cfv cfv cmpt vx cv cG cfv cli wbr vx cB wph vx cv cB wcel
      wa vm vn cG vx cv csn cL vx cv wph vx cv cB wcel wa cB vm cG vx cv csn
      cL vb wph ccnfld ctopn cfv vb cv crest co ccmp wcel vm cn vm cv cL cfv
      vb cv cres cmpt cG vb cv cres vb cv culm cfv wbr wi vb cB cpw wral vx cv
      cB wcel rmbllimpt.1 adantr wph vx cv cB wcel wa vx cv csn cB cvv vx cv
      csn cvv wcel wph vx cv cB wcel wa vx cv snex a1i wph vx cv cB wcel wa vx
      cv cB wph vx cv cB wcel simpr snssd elpwd ccnfld ctopn cfv vx cv csn
      crest co ccmp wcel wph vx cv cB wcel wa vx cv rmbllmsn a1i rmbllms wph
      vx cv cB wcel wa vx cv cB wcel vx cv vx cv csn wcel wph vx cv cB wcel
      simpr vx cv cB snidg syl rmbllmupt ralrimiva vn cn vx cv vn cv cL cfv
      cfv cmpt vx cv cG cfv cli wbr vn cn vj cv vn cv cL cfv cfv cmpt vj cv cG
      cfv cli wbr vx vj cB vx cv vj cv wceq vn cn vx cv vn cv cL cfv cfv cmpt
      vn cn vj cv vn cv cL cfv cfv cmpt vx cv cG cfv vj cv cG cfv cli vx cv vj
      cv wceq vn cn vx cv vn cv cL cfv cfv vj cv vn cv cL cfv cfv vx cv vj cv
      vn cv cL cfv fveq2 mpteq2dv vx cv vj cv cG fveq2 breq12d cbvralv sylib
      $.
$}

${
  $d r x k i u v $.
  $d n j $.
  $d x ph $.
  $d x A $.
  $d x F $.
  $d x G $.
  $d x H $.
  $d x L $.
  $d x N $.
  $d x j $.
  $d x n $.
  $d x b $.
  $d x m $.
  $d k ph $.
  $d k A $.
  $d k F $.
  $d k G $.
  $d k H $.
  $d k L $.
  $d k N $.
  $d k j $.
  $d k n $.
  $d k b $.
  $d k m $.
  $d i ph $.
  $d i A $.
  $d i F $.
  $d i G $.
  $d i H $.
  $d i L $.
  $d i N $.
  $d i j $.
  $d i n $.
  $d i b $.
  $d i m $.
  $d u ph $.
  $d u A $.
  $d u F $.
  $d u G $.
  $d u H $.
  $d u L $.
  $d u N $.
  $d u j $.
  $d u n $.
  $d u b $.
  $d u m $.
  $d v ph $.
  $d v A $.
  $d v F $.
  $d v G $.
  $d v H $.
  $d v L $.
  $d v N $.
  $d v j $.
  $d v n $.
  $d v b $.
  $d v m $.
  $d r A $.
  $d r F $.
  $d r G $.
  $d r H $.
  $d r N $.
  $d n A $.
  $d n H $.
  $d n L $.
  $d n N $.
  $d j A $.
  $d j H $.
  $d j N $.
  $d j F $.
  $d b G $.
  $d b L $.
  $d b N $.
  $d b m $.
  $d m L $.
  $d m N $.
  rmbllimall.1 $e |- ( ph -> F e. { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m
    A ) | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } ) $.
  rmbllimall.2 $e |- ( ph -> G e. { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m
    ( 0 ( ball ` ( abs o. - ) ) 1 ) ) | ( ( r ` 0 ) = 0 /\ ( 0 ( ball ` ( abs
    o. - ) ) 1 ) C_ dom ( CC _D r ) ) } ) $.
  rmbllimall.3 $e |- ( ph -> H : NN --> { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1
    ) ^m A ) | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } ) $.
  rmbllimall.4 $e |- ( ph -> L : NN --> { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1
    ) ^m ( 0 ( ball ` ( abs o. - ) ) 1 ) ) | ( ( r ` 0 ) = 0 /\ ( 0 ( ball ` (
    abs o. - ) ) 1 ) C_ dom ( CC _D r ) ) } ) $.
  rmbllimall.5 $e |- ( ph -> N : NN --> NN ) $.
  rmbllimall.6 $e |- ( ph -> A. n e. NN ( ( L ` n ) o. ( H ` n ) ) = ( _I |` A
    ) ) $.
  rmbllimall.7 $e |- ( ph -> A. j e. A ( n e. NN |-> ( ( ( H o. N ) ` n ) ` j
    ) ) ~~> ( F ` j ) ) $.
  rmbllimall.8 $e |- ( ph -> A. b e. ~P ( 0 ( ball ` ( abs o. - ) ) 1 ) ( ( (
    TopOpen ` CCfld ) |`t b ) e. Comp -> ( m e. NN |-> ( ( ( L o. N ) ` m ) |`
    b ) ) ( ~~>u ` b ) ( G |` b ) ) ) $.
  $( Preservation of a left inverse along any common subsequence. The
    convergence and inverse identities are quantified, with no freshness
    requirements on the antecedent. $)
  rmbllimall $p |- ( ph -> ( G o. F ) = ( _I |` A ) ) $=
    wph vx cA vk vv vi cF cG cH cL cN vr vu rmbllimall.1 rmbllimall.2
      rmbllimall.3 rmbllimall.4 rmbllimall.5 wph vk cv cn wcel wa vn cv cL cfv
      vn cv cH cfv ccom cid cA cres wceq vk cv cL cfv vk cv cH cfv ccom cid cA
      cres wceq vn cn vk cv vn cv vk cv wceq vn cv cL cfv vn cv cH cfv ccom vk
      cv cL cfv vk cv cH cfv ccom cid cA cres vn cv vk cv wceq vn cv cL cfv vk
      cv cL cfv vn cv cH cfv vk cv cH cfv vn cv vk cv cL fveq2 vn cv vk cv cH
      fveq2 coeq12d eqeq1d wph vn cv cL cfv vn cv cH cfv ccom cid cA cres wceq
      vn cn wral vk cv cn wcel rmbllimall.6 adantr wph vk cv cn wcel simpr
      rspcdva wph vx cv cA wcel wa vn cn vj cv vn cv cH cN ccom cfv cfv cmpt
      vj cv cF cfv cli wbr vi cn vx cv vi cv cH cN ccom cfv cfv cmpt vx cv cF
      cfv cli wbr vj cA vx cv vj cv vx cv wceq vn cn vj cv vn cv cH cN ccom
      cfv cfv cmpt vi cn vx cv vi cv cH cN ccom cfv cfv cmpt vj cv cF cfv vx
      cv cF cfv cli vj cv vx cv wceq vn cn vj cv vn cv cH cN ccom cfv cfv cmpt
      vn cn vx cv vn cv cH cN ccom cfv cfv cmpt vi cn vx cv vi cv cH cN ccom
      cfv cfv cmpt vj cv vx cv wceq vn cn vj cv vn cv cH cN ccom cfv cfv vx cv
      vn cv cH cN ccom cfv cfv vj cv vx cv vn cv cH cN ccom cfv fveq2 mpteq2dv
      vn vi cn vx cv vn cv cH cN ccom cfv cfv vx cv vi cv cH cN ccom cfv cfv
      vn cv vi cv wceq vx cv vn cv cH cN ccom cfv vi cv cH cN ccom cfv vn cv
      vi cv cH cN ccom fveq2 fveq1d cbvmptv eqtrdi vj cv vx cv cF fveq2
      breq12d wph vn cn vj cv vn cv cH cN ccom cfv cfv cmpt vj cv cF cfv cli
      wbr vj cA wral vx cv cA wcel rmbllimall.7 adantr wph vx cv cA wcel simpr
      rspcdva wph ccnfld ctopn cfv vb cv crest co ccmp wcel vm cn vm cv cL cN
      ccom cfv vb cv cres cmpt cG vb cv cres vb cv culm cfv wbr wi vb cc0 c1
      cabs cmin ccom cbl cfv co cpw wral ccnfld ctopn cfv vu cv crest co ccmp
      wcel vv cn vv cv cL cN ccom cfv vu cv cres cmpt cG vu cv cres vu cv culm
      cfv wbr wi vu cc0 c1 cabs cmin ccom cbl cfv co cpw wral rmbllimall.8
      ccnfld ctopn cfv vb cv crest co ccmp wcel vm cn vm cv cL cN ccom cfv vb
      cv cres cmpt cG vb cv cres vb cv culm cfv wbr wi ccnfld ctopn cfv vu cv
      crest co ccmp wcel vv cn vv cv cL cN ccom cfv vu cv cres cmpt cG vu cv
      cres vu cv culm cfv wbr wi vb vu cc0 c1 cabs cmin ccom cbl cfv co cpw vb
      cv vu cv wceq ccnfld ctopn cfv vb cv crest co ccmp wcel ccnfld ctopn cfv
      vu cv crest co ccmp wcel vm cn vm cv cL cN ccom cfv vb cv cres cmpt cG
      vb cv cres vb cv culm cfv wbr vv cn vv cv cL cN ccom cfv vu cv cres cmpt
      cG vu cv cres vu cv culm cfv wbr vb cv vu cv wceq ccnfld ctopn cfv vb cv
      crest co ccnfld ctopn cfv vu cv crest co ccmp vb cv vu cv ccnfld ctopn
      cfv crest oveq2 eleq1d vb cv vu cv wceq vm cn vm cv cL cN ccom cfv vb cv
      cres cmpt vv cn vv cv cL cN ccom cfv vu cv cres cmpt cG vb cv cres cG vu
      cv cres vb cv culm cfv vu cv culm cfv vb cv vu cv wceq vm cn vm cv cL cN
      ccom cfv vb cv cres cmpt vm cn vm cv cL cN ccom cfv vu cv cres cmpt vv
      cn vv cv cL cN ccom cfv vu cv cres cmpt vb cv vu cv wceq vm cn vm cv cL
      cN ccom cfv vb cv cres vm cv cL cN ccom cfv vu cv cres vb cv vu cv vm cv
      cL cN ccom cfv reseq2 mpteq2dv vm vv cn vm cv cL cN ccom cfv vu cv cres
      vv cv cL cN ccom cfv vu cv cres vm cv vv cv wceq vm cv cL cN ccom cfv vv
      cv cL cN ccom cfv vu cv vm cv vv cv cL cN ccom fveq2 reseq1d cbvmptv
      eqtrdi vb cv vu cv culm fveq2 vb cv vu cv cG reseq2 breq123d imbi12d
      cbvralv sylib rmbllimsub $.
$}

${
  $d d l $.
  $d d A $.
  $d d F $.
  $d d G $.
  $d l A $.
  $d l F $.
  $d l G $.
  $d r A $.
  $d r F $.
  $d r G $.
  $d r H $.
  $d r N $.
  $d n j $.
  $d n A $.
  $d n H $.
  $d n L $.
  $d n N $.
  $d j A $.
  $d j H $.
  $d j N $.
  $d j F $.
  $d b G $.
  $d b L $.
  $d b N $.
  $d b m $.
  $d m L $.
  $d m N $.
  rmbllimcand.1 $e |- ( ph -> F e. { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m
    A ) | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } ) $.
  rmbllimcand.2 $e |- ( ph -> G e. { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m
    ( 0 ( ball ` ( abs o. - ) ) 1 ) ) | ( ( r ` 0 ) = 0 /\ ( 0 ( ball ` ( abs
    o. - ) ) 1 ) C_ dom ( CC _D r ) ) } ) $.
  rmbllimcand.3 $e |- ( ph -> H : NN --> { r e. ( ( 0 ( ball ` ( abs o. - ) )
    1 ) ^m A ) | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } ) $.
  rmbllimcand.4 $e |- ( ph -> L : NN --> { r e. ( ( 0 ( ball ` ( abs o. - ) )
    1 ) ^m ( 0 ( ball ` ( abs o. - ) ) 1 ) ) | ( ( r ` 0 ) = 0 /\ ( 0 ( ball `
    ( abs o. - ) ) 1 ) C_ dom ( CC _D r ) ) } ) $.
  rmbllimcand.5 $e |- ( ph -> N : NN --> NN ) $.
  rmbllimcand.6 $e |- ( ph -> A. n e. NN ( ( L ` n ) o. ( H ` n ) ) = ( _I |`
    A ) ) $.
  rmbllimcand.7 $e |- ( ph -> A. j e. A ( n e. NN |-> ( ( ( H o. N ) ` n ) ` j
    ) ) ~~> ( F ` j ) ) $.
  rmbllimcand.8 $e |- ( ph -> A. b e. ~P ( 0 ( ball ` ( abs o. - ) ) 1 ) ( ( (
    TopOpen ` CCfld ) |`t b ) e. Comp -> ( m e. NN |-> ( ( ( L o. N ) ` m ) |`
    b ) ) ( ~~>u ` b ) ( G |` b ) ) ) $.
  rmbllimcand.def $e |- C = { d e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m A ) |
    ( ( d ` 0 ) = 0 /\ A C_ dom ( CC _D d ) /\ E. l e. ( ( 0 ( ball ` ( abs o.
    - ) ) 1 ) ^m ( 0 ( ball ` ( abs o. - ) ) 1 ) ) ( ( 0 ( ball ` ( abs o. - )
    ) 1 ) C_ dom ( CC _D l ) /\ ( l o. d ) = ( _I |` A ) ) ) } $.
  rmbllimcand.op $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  $( The limiting forward map is again a candidate. The limiting backward map
    supplies its holomorphic left inverse on the entire disk. $)
  rmbllimcand $p |- ( ph -> F e. C ) $=
    wph cA cc0 c1 cabs cmin ccom cbl cfv co cC cF cG vd vl rmbllimcand.def
      rmbllimcand.op cc0 c1 cabs cmin ccom cbl cfv co ccnfld ctopn cfv wcel
      wph rmdkbop a1i wph cA cF vr rmbllimcand.1 rmbllmf wph cA cF vr
      rmbllimcand.1 rmbllm0 wph cA cF vr rmbllimcand.1 rmbllmhol wph cc0 c1
      cabs cmin ccom cbl cfv co cG vr rmbllimcand.2 rmbllmf wph cc0 c1 cabs
      cmin ccom cbl cfv co cG vr rmbllimcand.2 rmbllmhol wph cA vj vm vn cF cG
      cH cL cN vr vb rmbllimcand.1 rmbllimcand.2 rmbllimcand.3 rmbllimcand.4
      rmbllimcand.5 rmbllimcand.6 rmbllimcand.7 rmbllimcand.8 rmbllimall rmnew
      $.
$}

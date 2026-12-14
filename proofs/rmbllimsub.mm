${
  $d r A $.
  $d r F $.
  $( The family of holomorphic disk maps normalized to have value zero at
    zero. $)
  rmbllmel $p |- ( F e. { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m A ) | ( (
    r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } <-> ( F e. ( ( 0 ( ball ` ( abs o.
    - ) ) 1 ) ^m A ) /\ ( ( F ` 0 ) = 0 /\ A C_ dom ( CC _D F ) ) ) ) $=
    cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa cc0 cF cfv cc0 wceq
      cA cc cF cdv co cdm wss wa vr cF cc0 c1 cabs cmin ccom cbl cfv co cA
      cmap co vr cv cF wceq cc0 vr cv cfv cc0 wceq cc0 cF cfv cc0 wceq cA cc
      vr cv cdv co cdm wss cA cc cF cdv co cdm wss vr cv cF wceq cc0 vr cv cfv
      cc0 cF cfv cc0 cc0 vr cv cF fveq1 eqeq1d vr cv cF wceq cc vr cv cdv co
      cdm cc cF cdv co cdm cA vr cv cF wceq cc vr cv cdv co cc cF cdv co vr cv
      cF cc cdv oveq2 dmeqd sseq2d anbi12d elrab $.
$}

${
  $d r A $.
  $d r F $.
  rmbllm.1 $e |- ( ph -> F e. { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m A )
    | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } ) $.
  $( A normalized disk map has the specified domain and codomain. $)
  rmbllmf $p |- ( ph -> F : A --> ( 0 ( ball ` ( abs o. - ) ) 1 ) ) $=
    wph cA cc0 c1 cabs cmin ccom cbl cfv co cF wph cF cc0 c1 cabs cmin ccom
      cbl cfv co cA cmap co wcel cc0 cF cfv cc0 wceq cA cc cF cdv co cdm wss
      wa wph cF cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1
      cabs cmin ccom cbl cfv co cA cmap co crab wcel cF cc0 c1 cabs cmin ccom
      cbl cfv co cA cmap co wcel cc0 cF cfv cc0 wceq cA cc cF cdv co cdm wss
      wa wa rmbllm.1 cA cF vr rmbllmel sylib simpld elmaprd $.
  $( Normalization at zero. $)
  rmbllm0 $p |- ( ph -> ( F ` 0 ) = 0 ) $=
    wph cF cc0 c1 cabs cmin ccom cbl cfv co cA cmap co wcel cc0 cF cfv cc0
      wceq cA cc cF cdv co cdm wss wph cF cc0 vr cv cfv cc0 wceq cA cc vr cv
      cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab
      wcel cF cc0 c1 cabs cmin ccom cbl cfv co cA cmap co wcel cc0 cF cfv cc0
      wceq cA cc cF cdv co cdm wss wa wa rmbllm.1 cA cF vr rmbllmel sylib
      simprld $.
  $( Holomorphicity of a normalized disk map. $)
  rmbllmhol $p |- ( ph -> A C_ dom ( CC _D F ) ) $=
    wph cF cc0 c1 cabs cmin ccom cbl cfv co cA cmap co wcel cc0 cF cfv cc0
      wceq cA cc cF cdv co cdm wss wph cF cc0 vr cv cfv cc0 wceq cA cc vr cv
      cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab
      wcel cF cc0 c1 cabs cmin ccom cbl cfv co cA cmap co wcel cc0 cF cfv cc0
      wceq cA cc cF cdv co cdm wss wa wa rmbllm.1 cA cF vr rmbllmel sylib
      simprrd $.
  $( Continuity of a normalized disk map into the disk. $)
  rmbllmcn $p |- ( ph -> F e. ( A -cn-> ( 0 ( ball ` ( abs o. - ) ) 1 ) ) ) $=
    wph cA cc0 c1 cabs cmin ccom cbl cfv co cF wph cA cF vr rmbllm.1 rmbllmf
      wph cA cF vr rmbllm.1 rmbllmhol cc0 c1 cabs cmin ccom cbl cfv co cc wss
      wph rmdkbss a1i rmancnb $.
$}

${
  $d r A $.
  $d r F $.
  rmbllmin.1 $e |- ( ph -> F : A --> ( 0 ( ball ` ( abs o. - ) ) 1 ) ) $.
  rmbllmin.2 $e |- ( ph -> ( F ` 0 ) = 0 ) $.
  rmbllmin.3 $e |- ( ph -> A C_ dom ( CC _D F ) ) $.
  $( A holomorphic disk map with the prescribed normalization belongs to the
    normalized family. $)
  rmbllmin $p |- ( ph -> F e. { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m A )
    | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } ) $=
    wph cF cc0 c1 cabs cmin ccom cbl cfv co cA cmap co wcel cc0 cF cfv cc0
      wceq cA cc cF cdv co cdm wss wa wa cF cc0 vr cv cfv cc0 wceq cA cc vr cv
      cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab
      wcel wph cF cc0 c1 cabs cmin ccom cbl cfv co cA cmap co wcel cc0 cF cfv
      cc0 wceq cA cc cF cdv co cdm wss wa wph cc0 c1 cabs cmin ccom cbl cfv co
      cA cF ccnfld ctopn cfv ccnfld ctopn cfv cc0 c1 cabs cmin ccom cbl cfv co
      ccnfld ctopn cfv wcel wph rmdkbop a1i wph cA cc0 c1 cabs cmin ccom cbl
      cfv co cF rmbllmin.1 rmbllmin.3 rmanop rmbllmin.1 elmapdd wph cc0 cF cfv
      cc0 wceq cA cc cF cdv co cdm wss rmbllmin.2 rmbllmin.3 jca jca cA cF vr
      rmbllmel sylibr $.
$}

${
  $d k t $.
  $d k ph $.
  $d k A $.
  $d k H $.
  $d k L $.
  $d k N $.
  $d t ph $.
  $d t A $.
  $d t H $.
  $d t L $.
  $d t N $.
  rmbllmsub.1 $e |- ( ph -> N : NN --> NN ) $.
  rmbllmsub.i $e |- ( ( ph /\ k e. NN ) -> ( ( L ` k ) o. ( H ` k ) ) = ( _I
    |` A ) ) $.
  $( The left inverse identity is inherited by any common reindexing. $)
  rmbllmsub $p |- ( ( ph /\ t e. NN ) -> ( ( ( L o. N ) ` t ) o. ( ( H o. N )
    ` t ) ) = ( _I |` A ) ) $=
    wph vt cv cn wcel wa vt cv cL cN ccom cfv vt cv cH cN ccom cfv ccom vt cv
      cN cfv cL cfv vt cv cN cfv cH cfv ccom cid cA cres wph vt cv cn wcel wa
      vt cv cL cN ccom cfv vt cv cN cfv cL cfv vt cv cH cN ccom cfv vt cv cN
      cfv cH cfv wph vt cv cn wcel wa cn cn vt cv cL cN wph cn cn cN wf vt cv
      cn wcel rmbllmsub.1 adantr wph vt cv cn wcel simpr fvco3d wph vt cv cn
      wcel wa cn cn vt cv cH cN wph cn cn cN wf vt cv cn wcel rmbllmsub.1
      adantr wph vt cv cn wcel simpr fvco3d coeq12d wph vt cv cn wcel wa vk cv
      cL cfv vk cv cH cfv ccom cid cA cres wceq vt cv cN cfv cL cfv vt cv cN
      cfv cH cfv ccom cid cA cres wceq vk cn vt cv cN cfv vk cv vt cv cN cfv
      wceq vk cv cL cfv vk cv cH cfv ccom vt cv cN cfv cL cfv vt cv cN cfv cH
      cfv ccom cid cA cres vk cv vt cv cN cfv wceq vk cv cL cfv vt cv cN cfv
      cL cfv vk cv cH cfv vt cv cN cfv cH cfv vk cv vt cv cN cfv cL fveq2 vk
      cv vt cv cN cfv cH fveq2 coeq12d eqeq1d wph vk cv cL cfv vk cv cH cfv
      ccom cid cA cres wceq vk cn wral vt cv cn wcel wph vk cv cL cfv vk cv cH
      cfv ccom cid cA cres wceq vk cn rmbllmsub.i ralrimiva adantr wph vt cv
      cn wcel wa cn cn vt cv cN wph cn cn cN wf vt cv cn wcel rmbllmsub.1
      adantr wph vt cv cn wcel simpr ffvelcdmd rspcdva eqtrd $.
$}

${
  $d x n b m t k r $.
  $d x ph $.
  $d x A $.
  $d x H $.
  $d x L $.
  $d x N $.
  $d x F $.
  $d x G $.
  $d n ph $.
  $d n A $.
  $d n H $.
  $d n L $.
  $d n N $.
  $d n F $.
  $d n G $.
  $d b ph $.
  $d b A $.
  $d b H $.
  $d b L $.
  $d b N $.
  $d b F $.
  $d b G $.
  $d m ph $.
  $d m A $.
  $d m H $.
  $d m L $.
  $d m N $.
  $d m F $.
  $d m G $.
  $d t ph $.
  $d t A $.
  $d t H $.
  $d t L $.
  $d t N $.
  $d t F $.
  $d t G $.
  $d k ph $.
  $d k A $.
  $d k H $.
  $d k L $.
  $d k N $.
  $d k F $.
  $d k G $.
  $d r A $.
  $d r F $.
  $d r G $.
  $d r H $.
  $d r N $.
  rmbllimsub.1 $e |- ( ph -> F e. { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m
    A ) | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } ) $.
  rmbllimsub.2 $e |- ( ph -> G e. { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m
    ( 0 ( ball ` ( abs o. - ) ) 1 ) ) | ( ( r ` 0 ) = 0 /\ ( 0 ( ball ` ( abs
    o. - ) ) 1 ) C_ dom ( CC _D r ) ) } ) $.
  rmbllimsub.3 $e |- ( ph -> H : NN --> { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1
    ) ^m A ) | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } ) $.
  rmbllimsub.4 $e |- ( ph -> L : NN --> { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1
    ) ^m ( 0 ( ball ` ( abs o. - ) ) 1 ) ) | ( ( r ` 0 ) = 0 /\ ( 0 ( ball ` (
    abs o. - ) ) 1 ) C_ dom ( CC _D r ) ) } ) $.
  rmbllimsub.5 $e |- ( ph -> N : NN --> NN ) $.
  rmbllimsub.i $e |- ( ( ph /\ k e. NN ) -> ( ( L ` k ) o. ( H ` k ) ) = ( _I
    |` A ) ) $.
  rmbllimsub.p $e |- ( ( ph /\ x e. A ) -> ( n e. NN |-> ( ( ( H o. N ) ` n )
    ` x ) ) ~~> ( F ` x ) ) $.
  rmbllimsub.u $e |- ( ph -> A. b e. ~P ( 0 ( ball ` ( abs o. - ) ) 1 ) ( ( (
    TopOpen ` CCfld ) |`t b ) e. Comp -> ( m e. NN |-> ( ( ( L o. N ) ` m ) |`
    b ) ) ( ~~>u ` b ) ( G |` b ) ) ) $.
  $( A common subsequence of normalized holomorphic disk maps with a
    holomorphic left inverse preserves that identity in the limit. Only
    pointwise convergence of the forward subsequence and compact convergence
    of the backward subsequence are required. $)
  rmbllimsub $p |- ( ph -> ( G o. F ) = ( _I |` A ) ) $=
    wph vx cA cc0 c1 cabs cmin ccom cbl cfv co vt vm vn cF cG cH cN ccom cL cN
      ccom vb wph cA cF wph cA cF vr rmbllimsub.1 rmbllmhol rmanss cc0 c1 cabs
      cmin ccom cbl cfv co cc wss wph rmdkbss a1i wph cA cF vr rmbllimsub.1
      rmbllmf wph cc0 c1 cabs cmin ccom cbl cfv co cG vr rmbllimsub.2 rmbllmcn
      rmbllimsub.u wph vt cv cn wcel wa cA vt cv cH cN ccom cfv vr wph vt cv
      cn wcel wa cn cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr
      cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab vt cv cH cN ccom wph cn
      cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin
      ccom cbl cfv co cA cmap co crab cH cN ccom wf vt cv cn wcel wph cn cn
      cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin
      ccom cbl cfv co cA cmap co crab cH cN rmbllimsub.3 rmbllimsub.5 fcod
      adantr wph vt cv cn wcel simpr ffvelcdmd rmbllmf wph vt cA vk cH cL cN
      rmbllimsub.5 rmbllimsub.i rmbllmsub rmbllimsub.p rmbllim $.
$}

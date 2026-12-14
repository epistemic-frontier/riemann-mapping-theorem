${
  rmmbud.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmmbud.2 $e |- ( ph -> B e. ( TopOpen ` CCfld ) ) $.
  rmmbud.3 $e |- ( ph -> F : A --> CC ) $.
  $( On an open set restriction commutes with the complex derivative, even
    before differentiability is known. $)
  rmmbud $p |- ( ph -> ( CC _D ( F |` B ) ) = ( ( CC _D F ) |` B ) ) $=
    wph cc cF cB cres cdv co cc cF cdv co cB ccnfld ctopn cfv cnt cfv cfv cres
      cc cF cdv co cB cres wph cc cc wss cA cc cF wf wa cA cc wss cB cc wss wa
      cc cF cB cres cdv co cc cF cdv co cB ccnfld ctopn cfv cnt cfv cfv cres
      wceq wph cc cc wss cA cc cF wf cc cc wss wph cc ssid a1i rmmbud.3 jca
      wph cA cc wss cB cc wss wph ccnfld ctopn cfv cc ctopon cfv wcel cA
      ccnfld ctopn cfv wcel cA cc wss ccnfld ctopn cfv ccnfld ctopn cfv eqid
      cnfldtopon rmmbud.1 cA ccnfld ctopn cfv cc toponss sylancr wph ccnfld
      ctopn cfv cc ctopon cfv wcel cB ccnfld ctopn cfv wcel cB cc wss ccnfld
      ctopn cfv ccnfld ctopn cfv eqid cnfldtopon rmmbud.2 cB ccnfld ctopn cfv
      cc toponss sylancr jca cA cB cc ccnfld ctopn cfv cF ccnfld ctopn cfv
      ccnfld ctopn cfv eqid ccnfld ctopn cfv cc ccnfld ctopn cfv ccnfld ctopn
      cfv eqid cnfldtopon toponrestid dvres syl2anc wph cB ccnfld ctopn cfv
      cnt cfv cfv cB cc cF cdv co wph ccnfld ctopn cfv ctop wcel cB ccnfld
      ctopn cfv wcel cB ccnfld ctopn cfv cnt cfv cfv cB wceq ccnfld ctopn cfv
      ccnfld ctopn cfv eqid cnfldtop rmmbud.2 cB ccnfld ctopn cfv isopn3i
      sylancr reseq2d eqtrd $.
$}

${
  $d m n $.
  $d m ph $.
  $d m A $.
  $d m B $.
  $d m F $.
  $d n ph $.
  $d n A $.
  $d n B $.
  $d n F $.
  rmmbus.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmmbus.2 $e |- ( ph -> B e. ( TopOpen ` CCfld ) ) $.
  rmmbus.3 $e |- ( ph -> B C_ A ) $.
  rmmbus.4 $e |- ( ph -> F : NN --> ( CC ^m A ) ) $.
  $( Restrict every term of a sequence of complex-valued functions to the same
    smaller open set. $)
  rmmbus $p |- ( ph -> ( m e. NN |-> ( ( F ` m ) |` B ) ) : NN --> ( CC ^m B )
    ) $=
    wph vm cn vm cv cF cfv cB cres cc cB cmap co wph vm cv cn wcel wa vm cv cF
      cfv cB cres cc cB cmap co wcel cB cc vm cv cF cfv cB cres wf wph vm cv
      cn wcel wa cA cc cB vm cv cF cfv wph vm cv cn wcel wa vm cv cF cfv cc cA
      cmap co wcel cA cc vm cv cF cfv wf wph vm cv cn wcel wa cn cc cA cmap co
      vm cv cF wph cn cc cA cmap co cF wf vm cv cn wcel rmmbus.4 adantr wph vm
      cv cn wcel simpr ffvelcdmd vm cv cF cfv cc cA elmapi syl wph cB cA wss
      vm cv cn wcel rmmbus.3 adantr fssresd wph vm cv cn wcel wa cc cB vm cv
      cF cfv cB cres cvv ccnfld ctopn cfv cc cvv wcel wph vm cv cn wcel wa
      cnex a1i wph cB ccnfld ctopn cfv wcel vm cv cn wcel rmmbus.2 adantr
      elmapd mpbird fmpttd $.
  $( The nth term of the restricted sequence is the restriction of the nth
    term. $)
  rmmbusv $p |- ( ( ph /\ n e. NN ) -> ( ( m e. NN |-> ( ( F ` m ) |` B ) ) `
    n ) = ( ( F ` n ) |` B ) ) $=
    wph vn cv cn wcel wa vm vn cv vm cv cF cfv cB cres vn cv cF cfv cB cres cn
      vm cn vm cv cF cfv cB cres cmpt cvv vm cn vm cv cF cfv cB cres cmpt eqid
      vm cv vn cv wceq vm cv cF cfv vn cv cF cfv cB vm cv vn cv cF fveq2
      reseq1d wph vn cv cn wcel simpr vn cv cF cfv cB cres cvv wcel wph vn cv
      cn wcel wa vn cv cF cfv cB vn cv cF fvex resex a1i fvmptd3 $.
  $( The derivative sequence on the smaller open set is the sequence of
    restricted derivatives. $)
  rmmbusd $p |- ( ph -> ( n e. NN |-> ( CC _D ( ( m e. NN |-> ( ( F ` m ) |` B
    ) ) ` n ) ) ) = ( n e. NN |-> ( ( CC _D ( F ` n ) ) |` B ) ) ) $=
    wph vn cn cc vn cv vm cn vm cv cF cfv cB cres cmpt cfv cdv co cc vn cv cF
      cfv cdv co cB cres wph vn cv cn wcel wa cc vn cv vm cn vm cv cF cfv cB
      cres cmpt cfv cdv co cc vn cv cF cfv cB cres cdv co cc vn cv cF cfv cdv
      co cB cres wph vn cv cn wcel wa vn cv vm cn vm cv cF cfv cB cres cmpt
      cfv vn cv cF cfv cB cres cc cdv wph cA cB vm vn cF rmmbus.1 rmmbus.2
      rmmbus.3 rmmbus.4 rmmbusv oveq2d wph vn cv cn wcel wa cA cB vn cv cF cfv
      wph cA ccnfld ctopn cfv wcel vn cv cn wcel rmmbus.1 adantr wph cB ccnfld
      ctopn cfv wcel vn cv cn wcel rmmbus.2 adantr wph vn cv cn wcel wa vn cv
      cF cfv cc cA cmap co wcel cA cc vn cv cF cfv wf wph vn cv cn wcel wa cn
      cc cA cmap co vn cv cF wph cn cc cA cmap co cF wf vn cv cn wcel rmmbus.4
      adantr wph vn cv cn wcel simpr ffvelcdmd vn cv cF cfv cc cA elmapi syl
      rmmbud eqtrd mpteq2dva $.
$}

${
  $d m n j $.
  $d m ph $.
  $d m A $.
  $d m B $.
  $d m F $.
  $d m G $.
  $d n ph $.
  $d n A $.
  $d n B $.
  $d n F $.
  $d n G $.
  $d j ph $.
  $d j A $.
  $d j B $.
  $d j F $.
  $d j G $.
  rmmbupt.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmmbupt.2 $e |- ( ph -> B e. ( TopOpen ` CCfld ) ) $.
  rmmbupt.3 $e |- ( ph -> B C_ A ) $.
  rmmbupt.4 $e |- ( ph -> F : NN --> ( CC ^m A ) ) $.
  rmmbupt.5 $e |- ( ph -> G : A --> CC ) $.
  rmmbupt.6 $e |- ( ph -> A. j e. A ( n e. NN |-> ( ( F ` n ) ` j ) ) ~~> ( G
    ` j ) ) $.
  $( Pointwise convergence restricts to each open patch. $)
  rmmbupt $p |- ( ( ph /\ j e. B ) -> ( n e. NN |-> ( ( ( m e. NN |-> ( ( F `
    m ) |` B ) ) ` n ) ` j ) ) ~~> ( ( G |` B ) ` j ) ) $=
    wph vj cv cB wcel wa vn cn vj cv vn cv cF cfv cfv cmpt vj cv cG cfv vn cn
      vj cv vn cv vm cn vm cv cF cfv cB cres cmpt cfv cfv cmpt vj cv cG cB
      cres cfv cli wph vj cv cB wcel vj cv cA wcel vn cn vj cv vn cv cF cfv
      cfv cmpt vj cv cG cfv cli wbr wph cB cA vj cv rmmbupt.3 sselda wph vn cn
      vj cv vn cv cF cfv cfv cmpt vj cv cG cfv cli wbr vj cA rmmbupt.6
      r19.21bi syldan wph vj cv cB wcel wa vn cn vj cv vn cv vm cn vm cv cF
      cfv cB cres cmpt cfv cfv vj cv vn cv cF cfv cfv wph vj cv cB wcel wa vn
      cv cn wcel wa vj cv vn cv vm cn vm cv cF cfv cB cres cmpt cfv cfv vj cv
      vn cv cF cfv cB cres cfv vj cv vn cv cF cfv cfv wph vj cv cB wcel wa vn
      cv cn wcel wa vj cv vn cv vm cn vm cv cF cfv cB cres cmpt cfv vn cv cF
      cfv cB cres wph vj cv cB wcel wa wph vn cv cn wcel vn cv vm cn vm cv cF
      cfv cB cres cmpt cfv vn cv cF cfv cB cres wceq wph vj cv cB wcel simpl
      wph cA cB vm vn cF rmmbupt.1 rmmbupt.2 rmmbupt.3 rmmbupt.4 rmmbusv sylan
      fveq1d wph vj cv cB wcel wa vn cv cn wcel wa vj cv cB vn cv cF cfv wph
      vj cv cB wcel vn cv cn wcel simplr fvresd eqtrd mpteq2dva wph vj cv cB
      wcel wa vj cv cB cG wph vj cv cB wcel simpr fvresd 3brtr4d $.
  rmmbupt.7 $e |- ( ph -> ( n e. NN |-> ( ( CC _D ( F ` n ) ) |` B ) ) e. dom
    ( ~~>u ` B ) ) $.
  $( Identify the derivative on a patch with the uniform limit of the
    restricted derivatives. The functions themselves need only converge
    pointwise. $)
  rmmbupder $p |- ( ph -> ( ( CC _D G ) |` B ) = ( ( ~~>u ` B ) ` ( n e. NN
    |-> ( ( CC _D ( F ` n ) ) |` B ) ) ) ) $=
    wph cc cG cB cres cdv co cc cG cdv co cB cres vn cn cc vn cv cF cfv cdv co
      cB cres cmpt cB culm cfv cfv wph cA cB cG rmmbupt.1 rmmbupt.2 rmmbupt.5
      rmmbud wph vj cc vn vm cn vm cv cF cfv cB cres cmpt cG cB cres vn cn cc
      vn cv cF cfv cdv co cB cres cmpt cB culm cfv cfv c1 cB cn nnuz cc cr cc
      cpr wcel wph cnelprrecn a1i c1 cz wcel wph 1z a1i wph cA cB vm cF
      rmmbupt.1 rmmbupt.2 rmmbupt.3 rmmbupt.4 rmmbus wph cA cc cB cG rmmbupt.5
      rmmbupt.3 fssresd wph cA cB vj vm vn cF cG rmmbupt.1 rmmbupt.2 rmmbupt.3
      rmmbupt.4 rmmbupt.5 rmmbupt.6 rmmbupt wph vn cn cc vn cv vm cn vm cv cF
      cfv cB cres cmpt cfv cdv co cmpt vn cn cc vn cv cF cfv cdv co cB cres
      cmpt vn cn cc vn cv cF cfv cdv co cB cres cmpt cB culm cfv cfv cB culm
      cfv wph cA cB vm vn cF rmmbupt.1 rmmbupt.2 rmmbupt.3 rmmbupt.4 rmmbusd
      wph vn cn cc vn cv cF cfv cdv co cB cres cmpt cB culm cfv cdm wcel vn cn
      cc vn cv cF cfv cdv co cB cres cmpt vn cn cc vn cv cF cfv cdv co cB cres
      cmpt cB culm cfv cfv cB culm cfv wbr rmmbupt.7 cB vn cn cc vn cv cF cfv
      cdv co cB cres cmpt ulmdm sylib eqbrtrd ulmdv eqtr3d $.
  $( Uniform convergence of the derivatives on one open patch ensures
    holomorphicity there. $)
  rmmbuphol $p |- ( ph -> B C_ dom ( CC _D G ) ) $=
    wph cc cG cdv co cB cres cdm cB wceq cB cc cG cdv co cdm wss wph cc cG cdv
      co cB cres cdm vn cn cc vn cv cF cfv cdv co cB cres cmpt cB culm cfv cfv
      cdm cB wph cc cG cdv co cB cres vn cn cc vn cv cF cfv cdv co cB cres
      cmpt cB culm cfv cfv wph cA cB vj vn cF cG rmmbupt.1 rmmbupt.2 rmmbupt.3
      rmmbupt.4 rmmbupt.5 rmmbupt.6 rmmbupt.7 rmmbupder dmeqd wph cB cc vn cn
      cc vn cv cF cfv cdv co cB cres cmpt cB culm cfv cfv wph vn cn cc vn cv
      cF cfv cdv co cB cres cmpt vn cn cc vn cv cF cfv cdv co cB cres cmpt cB
      culm cfv cfv cB culm cfv wbr cB cc vn cn cc vn cv cF cfv cdv co cB cres
      cmpt cB culm cfv cfv wf wph vn cn cc vn cv cF cfv cdv co cB cres cmpt cB
      culm cfv cdm wcel vn cn cc vn cv cF cfv cdv co cB cres cmpt vn cn cc vn
      cv cF cfv cdv co cB cres cmpt cB culm cfv cfv cB culm cfv wbr rmmbupt.7
      cB vn cn cc vn cv cF cfv cdv co cB cres cmpt ulmdm sylib cB vn cn cc vn
      cv cF cfv cdv co cB cres cmpt vn cn cc vn cv cF cfv cdv co cB cres cmpt
      cB culm cfv cfv ulmcl syl fdmd eqtrd cB cc cG cdv co ssdmres sylibr $.
$}

${
  $d n j k x b $.
  $d n ph $.
  $d n A $.
  $d n F $.
  $d n G $.
  $d j ph $.
  $d j A $.
  $d j F $.
  $d j G $.
  $d k ph $.
  $d k A $.
  $d k F $.
  $d k G $.
  $d x ph $.
  $d x A $.
  $d x F $.
  $d x G $.
  $d b ph $.
  $d b A $.
  $d b F $.
  $d b G $.
  rmmbuhol.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmmbuhol.2 $e |- ( ph -> F : NN --> ( CC ^m A ) ) $.
  rmmbuhol.3 $e |- ( ph -> G : A --> CC ) $.
  rmmbuhol.4 $e |- ( ph -> A. j e. A ( n e. NN |-> ( ( F ` n ) ` j ) ) ~~> ( G
    ` j ) ) $.
  rmmbuhol.5 $e |- ( ph -> A. x e. A E. b e. ( TopOpen ` CCfld ) ( x e. b /\ b
    C_ A /\ ( n e. NN |-> ( ( CC _D ( F ` n ) ) |` b ) ) e. dom ( ~~>u ` b ) )
    ) $.
  $( The pointwise limit is holomorphic if each point has a neighborhood on
    which the sequence of restricted derivatives converges uniformly. $)
  rmmbuhol $p |- ( ph -> A C_ dom ( CC _D G ) ) $=
    wph vx cA cc cG cdv co cdm wph vx cv cA wcel vx cv cc cG cdv co cdm wcel
      wph vx cv cA wcel wa vx cv vb cv wcel vb cv cA wss vn cn cc vn cv cF cfv
      cdv co vb cv cres cmpt vb cv culm cfv cdm wcel w3a vx cv cc cG cdv co
      cdm wcel vb ccnfld ctopn cfv wph vx cv vb cv wcel vb cv cA wss vn cn cc
      vn cv cF cfv cdv co vb cv cres cmpt vb cv culm cfv cdm wcel w3a vb
      ccnfld ctopn cfv wrex vx cA rmmbuhol.5 r19.21bi wph vx cv cA wcel wa vb
      cv ccnfld ctopn cfv wcel vx cv vb cv wcel vb cv cA wss vn cn cc vn cv cF
      cfv cdv co vb cv cres cmpt vb cv culm cfv cdm wcel w3a wa wa vb cv cc cG
      cdv co cdm vx cv wph vx cv cA wcel wa vb cv ccnfld ctopn cfv wcel vx cv
      vb cv wcel vb cv cA wss vn cn cc vn cv cF cfv cdv co vb cv cres cmpt vb
      cv culm cfv cdm wcel w3a wa wa cA vb cv vj vk cF cG wph vx cv cA wcel wa
      cA ccnfld ctopn cfv wcel vb cv ccnfld ctopn cfv wcel vx cv vb cv wcel vb
      cv cA wss vn cn cc vn cv cF cfv cdv co vb cv cres cmpt vb cv culm cfv
      cdm wcel w3a wa wph cA ccnfld ctopn cfv wcel vx cv cA wcel rmmbuhol.1
      adantr adantr wph vx cv cA wcel wa vb cv ccnfld ctopn cfv wcel vx cv vb
      cv wcel vb cv cA wss vn cn cc vn cv cF cfv cdv co vb cv cres cmpt vb cv
      culm cfv cdm wcel w3a simprl wph vx cv cA wcel wa vb cv ccnfld ctopn cfv
      wcel vx cv vb cv wcel vb cv cA wss vn cn cc vn cv cF cfv cdv co vb cv
      cres cmpt vb cv culm cfv cdm wcel w3a wa wa vx cv vb cv wcel vb cv cA
      wss vn cn cc vn cv cF cfv cdv co vb cv cres cmpt vb cv culm cfv cdm wcel
      wph vx cv cA wcel wa vb cv ccnfld ctopn cfv wcel vx cv vb cv wcel vb cv
      cA wss vn cn cc vn cv cF cfv cdv co vb cv cres cmpt vb cv culm cfv cdm
      wcel w3a simprr simp2d wph vx cv cA wcel wa cn cc cA cmap co cF wf vb cv
      ccnfld ctopn cfv wcel vx cv vb cv wcel vb cv cA wss vn cn cc vn cv cF
      cfv cdv co vb cv cres cmpt vb cv culm cfv cdm wcel w3a wa wph cn cc cA
      cmap co cF wf vx cv cA wcel rmmbuhol.2 adantr adantr wph vx cv cA wcel
      wa cA cc cG wf vb cv ccnfld ctopn cfv wcel vx cv vb cv wcel vb cv cA wss
      vn cn cc vn cv cF cfv cdv co vb cv cres cmpt vb cv culm cfv cdm wcel w3a
      wa wph cA cc cG wf vx cv cA wcel rmmbuhol.3 adantr adantr wph vx cv cA
      wcel wa vk cn vj cv vk cv cF cfv cfv cmpt vj cv cG cfv cli wbr vj cA
      wral vb cv ccnfld ctopn cfv wcel vx cv vb cv wcel vb cv cA wss vn cn cc
      vn cv cF cfv cdv co vb cv cres cmpt vb cv culm cfv cdm wcel w3a wa wph
      vk cn vj cv vk cv cF cfv cfv cmpt vj cv cG cfv cli wbr vj cA wral vx cv
      cA wcel wph vn cn vj cv vn cv cF cfv cfv cmpt vj cv cG cfv cli wbr vj cA
      wral vk cn vj cv vk cv cF cfv cfv cmpt vj cv cG cfv cli wbr vj cA wral
      rmmbuhol.4 vn cn vj cv vn cv cF cfv cfv cmpt vj cv cG cfv cli wbr vk cn
      vj cv vk cv cF cfv cfv cmpt vj cv cG cfv cli wbr vj cA vn cn vj cv vn cv
      cF cfv cfv cmpt vk cn vj cv vk cv cF cfv cfv cmpt vj cv cG cfv cli vn vk
      cn vj cv vn cv cF cfv cfv vj cv vk cv cF cfv cfv vn cv vk cv wceq vj cv
      vn cv cF cfv vk cv cF cfv vn cv vk cv cF fveq2 fveq1d cbvmptv breq1i
      ralbii sylib adantr adantr wph vx cv cA wcel wa vb cv ccnfld ctopn cfv
      wcel vx cv vb cv wcel vb cv cA wss vn cn cc vn cv cF cfv cdv co vb cv
      cres cmpt vb cv culm cfv cdm wcel w3a wa wa vk cn cc vk cv cF cfv cdv co
      vb cv cres cmpt vn cn cc vn cv cF cfv cdv co vb cv cres cmpt vb cv culm
      cfv cdm vn vk cn cc vn cv cF cfv cdv co vb cv cres cc vk cv cF cfv cdv
      co vb cv cres vn cv vk cv wceq cc vn cv cF cfv cdv co cc vk cv cF cfv
      cdv co vb cv vn cv vk cv wceq vn cv cF cfv vk cv cF cfv cc cdv vn cv vk
      cv cF fveq2 oveq2d reseq1d cbvmptv wph vx cv cA wcel wa vb cv ccnfld
      ctopn cfv wcel vx cv vb cv wcel vb cv cA wss vn cn cc vn cv cF cfv cdv
      co vb cv cres cmpt vb cv culm cfv cdm wcel w3a wa wa vx cv vb cv wcel vb
      cv cA wss vn cn cc vn cv cF cfv cdv co vb cv cres cmpt vb cv culm cfv
      cdm wcel wph vx cv cA wcel wa vb cv ccnfld ctopn cfv wcel vx cv vb cv
      wcel vb cv cA wss vn cn cc vn cv cF cfv cdv co vb cv cres cmpt vb cv
      culm cfv cdm wcel w3a simprr simp3d eqeltrrid rmmbuphol wph vx cv cA
      wcel wa vb cv ccnfld ctopn cfv wcel vx cv vb cv wcel vb cv cA wss vn cn
      cc vn cv cF cfv cdv co vb cv cres cmpt vb cv culm cfv cdm wcel w3a wa wa
      vx cv vb cv wcel vb cv cA wss vn cn cc vn cv cF cfv cdv co vb cv cres
      cmpt vb cv culm cfv cdm wcel wph vx cv cA wcel wa vb cv ccnfld ctopn cfv
      wcel vx cv vb cv wcel vb cv cA wss vn cn cc vn cv cF cfv cdv co vb cv
      cres cmpt vb cv culm cfv cdm wcel w3a simprr simp1d sseldd rexlimddv ex
      ssrdv $.
$}

${
  $d r A $.
  $d r F $.
  $( Unpack the family of holomorphic disk-valued functions fixing zero. $)
  rmmbnf $p |- ( F e. { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m A ) | ( ( r
    ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } <-> ( F e. ( ( 0 ( ball ` ( abs o. -
    ) ) 1 ) ^m A ) /\ ( ( F ` 0 ) = 0 /\ A C_ dom ( CC _D F ) ) ) ) $=
    cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa cc0 cF cfv cc0 wceq
      cA cc cF cdv co cdm wss wa vr cF cc0 c1 cabs cmin ccom cbl cfv co cA
      cmap co vr cv cF wceq cc0 vr cv cfv cc0 wceq cc0 cF cfv cc0 wceq cA cc
      vr cv cdv co cdm wss cA cc cF cdv co cdm wss vr cv cF wceq cc0 vr cv cfv
      cc0 cF cfv cc0 cc0 vr cv cF fveq1 eqeq1d vr cv cF wceq cc vr cv cdv co
      cdm cc cF cdv co cdm cA vr cv cF wceq cc vr cv cdv co cc cF cdv co vr cv
      cF cc cdv oveq2 dmeqd sseq2d anbi12d elrab $.
$}

${
  $d r n $.
  $d r ph $.
  $d r A $.
  $d r F $.
  $d n ph $.
  $d n A $.
  $d n F $.
  rmmbnfseq.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmmbnfseq.2 $e |- ( ph -> F : NN --> { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1
    ) ^m A ) | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } ) $.
  $( The sequence written as a map of its evaluations is a sequence of
    complex-valued functions. $)
  rmmbnfseq $p |- ( ph -> ( n e. NN |-> ( F ` n ) ) : NN --> ( CC ^m A ) ) $=
    wph vn cn vn cv cF cfv cc cA cmap co wph vn cv cn wcel wa vn cv cF cfv cc
      cA cmap co wcel cA cc vn cv cF cfv wf wph vn cv cn wcel wa cA cc0 c1
      cabs cmin ccom cbl cfv co cc vn cv cF cfv wph vn cv cn wcel wa vn cv cF
      cfv cc0 c1 cabs cmin ccom cbl cfv co cA cmap co wcel cA cc0 c1 cabs cmin
      ccom cbl cfv co vn cv cF cfv wf wph vn cv cn wcel wa vn cv cF cfv cc0 c1
      cabs cmin ccom cbl cfv co cA cmap co wcel cc0 vn cv cF cfv cfv cc0 wceq
      cA cc vn cv cF cfv cdv co cdm wss wa wph vn cv cn wcel wa vn cv cF cfv
      cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin
      ccom cbl cfv co cA cmap co crab wcel vn cv cF cfv cc0 c1 cabs cmin ccom
      cbl cfv co cA cmap co wcel cc0 vn cv cF cfv cfv cc0 wceq cA cc vn cv cF
      cfv cdv co cdm wss wa wa wph vn cv cn wcel wa cn cc0 vr cv cfv cc0 wceq
      cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA
      cmap co crab vn cv cF wph cn cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co
      cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab cF wf vn
      cv cn wcel rmmbnfseq.2 adantr wph vn cv cn wcel simpr ffvelcdmd cA vn cv
      cF cfv vr rmmbnf sylib simpld vn cv cF cfv cc0 c1 cabs cmin ccom cbl cfv
      co cA elmapi syl cc0 c1 cabs cmin ccom cbl cfv co cc wss wph vn cv cn
      wcel wa rmdkbss a1i fssd wph vn cv cn wcel wa cc cA vn cv cF cfv cvv
      ccnfld ctopn cfv cc cvv wcel wph vn cv cn wcel wa cnex a1i wph cA ccnfld
      ctopn cfv wcel vn cv cn wcel rmmbnfseq.1 adantr elmapd mpbird fmpttd $.
  $( The disk-valued family is contained in the complex function space. $)
  rmmbnfmap $p |- ( ph -> F : NN --> ( CC ^m A ) ) $=
    wph cn cc cA cmap co cF wf cn cc cA cmap co vn cn vn cv cF cfv cmpt wf wph
      cA vn cF vr rmmbnfseq.1 rmmbnfseq.2 rmmbnfseq wph cn cc cA cmap co cF vn
      cn vn cv cF cfv cmpt wph vn cn cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co
      cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab cF
      rmmbnfseq.2 feqmptd feq1d mpbird $.
  $( The constant sequence of values at zero converges to zero. $)
  rmmbnf0 $p |- ( ph -> ( n e. NN |-> ( ( F ` n ) ` 0 ) ) ~~> 0 ) $=
    wph vn cn cc0 vn cv cF cfv cfv cmpt cn cc0 csn cxp cc0 cli wph vn cn cc0
      vn cv cF cfv cfv cmpt vn cn cc0 cmpt cn cc0 csn cxp wph vn cn cc0 vn cv
      cF cfv cfv cc0 wph vn cv cn wcel wa cc0 vn cv cF cfv cfv cc0 wceq cA cc
      vn cv cF cfv cdv co cdm wss wph vn cv cn wcel wa vn cv cF cfv cc0 c1
      cabs cmin ccom cbl cfv co cA cmap co wcel cc0 vn cv cF cfv cfv cc0 wceq
      cA cc vn cv cF cfv cdv co cdm wss wa wph vn cv cn wcel wa vn cv cF cfv
      cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin
      ccom cbl cfv co cA cmap co crab wcel vn cv cF cfv cc0 c1 cabs cmin ccom
      cbl cfv co cA cmap co wcel cc0 vn cv cF cfv cfv cc0 wceq cA cc vn cv cF
      cfv cdv co cdm wss wa wa wph vn cv cn wcel wa cn cc0 vr cv cfv cc0 wceq
      cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA
      cmap co crab vn cv cF wph cn cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co
      cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab cF wf vn
      cv cn wcel rmmbnfseq.2 adantr wph vn cv cn wcel simpr ffvelcdmd cA vn cv
      cF cfv vr rmmbnf sylib simprd simpld mpteq2dva vn cn cc0 fconstmpt
      eqtr4di cc0 cc wcel c1 cz wcel cn cc0 csn cxp cc0 cli wbr 0cn 1z cc0 c1
      cn c1 cn wcel c1 cuz cfv cn wss 1nn c1 uznnssnn ax-mp nnex climconst2
      mp2an eqbrtrdi $.
$}

${
  $d x b j n r $.
  $d x ph $.
  $d x A $.
  $d x F $.
  $d x G $.
  $d b ph $.
  $d b A $.
  $d b F $.
  $d b G $.
  $d j ph $.
  $d j A $.
  $d j F $.
  $d j G $.
  $d n ph $.
  $d n A $.
  $d n F $.
  $d n G $.
  $d r ph $.
  $d r A $.
  $d r F $.
  $d r G $.
  rmmbmont.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmmbmont.2 $e |- ( ph -> 0 e. A ) $.
  rmmbmont.3 $e |- ( ph -> F : NN --> { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1 )
    ^m A ) | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } ) $.
  rmmbmont.4 $e |- ( ph -> G : A --> ( 0 ( ball ` ( abs o. - ) ) 1 ) ) $.
  rmmbmont.5 $e |- ( ph -> A. j e. A ( n e. NN |-> ( ( F ` n ) ` j ) ) ~~> ( G
    ` j ) ) $.
  rmmbmont.6 $e |- ( ph -> A. x e. A E. b e. ( TopOpen ` CCfld ) ( x e. b /\ b
    C_ A /\ ( n e. NN |-> ( ( CC _D ( F ` n ) ) |` b ) ) e. dom ( ~~>u ` b ) )
    ) $.
  $( A disk-valued pointwise limit of normalized maps belongs to the same
    holomorphic family under local uniform convergence of their derivatives.
    This is a closure criterion and does not assert existence of a converging
    subsequence. $)
  rmmbmont $p |- ( ph -> G e. { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m A )
    | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } ) $=
    wph cG cc0 c1 cabs cmin ccom cbl cfv co cA cmap co wcel cc0 cG cfv cc0
      wceq cA cc cG cdv co cdm wss wa wa cG cc0 vr cv cfv cc0 wceq cA cc vr cv
      cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab
      wcel wph cG cc0 c1 cabs cmin ccom cbl cfv co cA cmap co wcel cc0 cG cfv
      cc0 wceq cA cc cG cdv co cdm wss wa wph cG cc0 c1 cabs cmin ccom cbl cfv
      co cA cmap co wcel cA cc0 c1 cabs cmin ccom cbl cfv co cG wf rmmbmont.4
      wph cc0 c1 cabs cmin ccom cbl cfv co cA cG ccnfld ctopn cfv ccnfld ctopn
      cfv cc0 c1 cabs cmin ccom cbl cfv co ccnfld ctopn cfv wcel wph rmdkbop
      a1i rmmbmont.1 elmapd mpbird wph cc0 cG cfv cc0 wceq cA cc cG cdv co cdm
      wss wph vn cn cc0 vn cv cF cfv cfv cmpt cc0 cG cfv cli wbr vn cn cc0 vn
      cv cF cfv cfv cmpt cc0 cli wbr cc0 cG cfv cc0 wceq wph vn cn vj cv vn cv
      cF cfv cfv cmpt vj cv cG cfv cli wbr vn cn cc0 vn cv cF cfv cfv cmpt cc0
      cG cfv cli wbr vj cA cc0 vj cv cc0 wceq vn cn vj cv vn cv cF cfv cfv
      cmpt vn cn cc0 vn cv cF cfv cfv cmpt vj cv cG cfv cc0 cG cfv cli vj cv
      cc0 wceq vn cn vj cv vn cv cF cfv cfv cc0 vn cv cF cfv cfv vj cv cc0 vn
      cv cF cfv fveq2 mpteq2dv vj cv cc0 cG fveq2 breq12d rmmbmont.5
      rmmbmont.2 rspcdva wph cA vn cF vr rmmbmont.1 rmmbmont.3 rmmbnf0 cc0 cG
      cfv cc0 vn cn cc0 vn cv cF cfv cfv cmpt climuni syl2anc wph vx cA vj vn
      cF cG vb rmmbmont.1 wph cA cF vr rmmbmont.1 rmmbmont.3 rmmbnfmap wph cA
      cc0 c1 cabs cmin ccom cbl cfv co cc cG rmmbmont.4 cc0 c1 cabs cmin ccom
      cbl cfv co cc wss wph rmdkbss a1i fssd rmmbmont.5 rmmbmont.6 rmmbuhol
      jca jca cA cG vr rmmbnf sylibr $.
$}

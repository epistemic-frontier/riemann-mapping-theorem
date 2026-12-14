${
  $d m F $.
  $d m B $.
  $d m I $.
  rmmbcafv.1 $e |- ( ph -> I e. NN ) $.
  rmmbcafv.2 $e |- ( ph -> X e. B ) $.
  $( Evaluation of the restricted function sequence. $)
  rmmbcafv $p |- ( ph -> ( ( ( m e. NN |-> ( ( F ` m ) |` B ) ) ` I ) ` X ) =
    ( ( F ` I ) ` X ) ) $=
    wph cX cI vm cn vm cv cF cfv cB cres cmpt cfv cfv cX cI cF cfv cB cres cfv
      cX cI cF cfv cfv wph cX cI vm cn vm cv cF cfv cB cres cmpt cfv cI cF cfv
      cB cres wph cI cn wcel cI vm cn vm cv cF cfv cB cres cmpt cfv cI cF cfv
      cB cres wceq rmmbcafv.1 vm cI vm cv cF cfv cB cres cI cF cfv cB cres cn
      vm cn vm cv cF cfv cB cres cmpt vm cv cI wceq vm cv cF cfv cI cF cfv cB
      vm cv cI cF fveq2 reseq1d vm cn vm cv cF cfv cB cres cmpt eqid cI cF cfv
      cB cI cF fvex resex fvmpt syl fveq1d wph cX cB cI cF cfv rmmbcafv.2
      fvresd eqtrd $.
$}

${
  $d n F $.
  $d n B $.
  $d n I $.
  rmmbcadv.1 $e |- ( ph -> I e. NN ) $.
  rmmbcadv.2 $e |- ( ph -> X e. B ) $.
  $( Evaluation of the restricted derivative sequence. $)
  rmmbcadv $p |- ( ph -> ( ( ( n e. NN |-> ( ( CC _D ( F ` n ) ) |` B ) ) ` I
    ) ` X ) = ( ( CC _D ( F ` I ) ) ` X ) ) $=
    wph cX cI vn cn cc vn cv cF cfv cdv co cB cres cmpt cfv cfv cX cc cI cF
      cfv cdv co cB cres cfv cX cc cI cF cfv cdv co cfv wph cX cI vn cn cc vn
      cv cF cfv cdv co cB cres cmpt cfv cc cI cF cfv cdv co cB cres wph cI cn
      wcel cI vn cn cc vn cv cF cfv cdv co cB cres cmpt cfv cc cI cF cfv cdv
      co cB cres wceq rmmbcadv.1 vn cI cc vn cv cF cfv cdv co cB cres cc cI cF
      cfv cdv co cB cres cn vn cn cc vn cv cF cfv cdv co cB cres cmpt vn cv cI
      wceq cc vn cv cF cfv cdv co cc cI cF cfv cdv co cB vn cv cI wceq vn cv
      cF cfv cI cF cfv cc cdv vn cv cI cF fveq2 oveq2d reseq1d vn cn cc vn cv
      cF cfv cdv co cB cres cmpt eqid cc cI cF cfv cdv co cB cc cI cF cfv cdv
      ovex resex fvmpt syl fveq1d wph cX cB cc cI cF cfv cdv co rmmbcadv.2
      fvresd eqtrd $.
$}

${
  $d m x j k y $.
  $d m B $.
  $d m F $.
  $d x B $.
  $d x F $.
  $d j B $.
  $d j F $.
  $d k B $.
  $d k F $.
  $d y B $.
  $d y F $.
  rmmbfcau.1 $e |- ( ph -> B e. _V ) $.
  rmmbfcau.2 $e |- ( ph -> ( m e. NN |-> ( ( F ` m ) |` B ) ) : NN --> ( CC ^m
    B ) ) $.
  $( Uniform convergence is equivalent to the Cauchy criterion written
    directly with the original point values. $)
  rmmbfcau $p |- ( ph -> ( ( m e. NN |-> ( ( F ` m ) |` B ) ) e. dom ( ~~>u `
    B ) <-> A. x e. RR+ E. j e. NN A. k e. ( ZZ>= ` j ) A. y e. B ( abs ` ( (
    ( F ` k ) ` y ) - ( ( F ` j ) ` y ) ) ) < x ) ) $=
    wph cB cvv wcel cn cc cB cmap co vm cn vm cv cF cfv cB cres cmpt wf wa vm
      cn vm cv cF cfv cB cres cmpt cB culm cfv cdm wcel vy cv vk cv cF cfv cfv
      vy cv vj cv cF cfv cfv cmin co cabs cfv vx cv clt wbr vy cB wral vk vj
      cv cuz cfv wral vj cn wrex vx crp wral wb wph cB cvv wcel cn cc cB cmap
      co vm cn vm cv cF cfv cB cres cmpt wf rmmbfcau.1 rmmbfcau.2 jca cB cvv
      wcel cn cc cB cmap co vm cn vm cv cF cfv cB cres cmpt wf wa vm cn vm cv
      cF cfv cB cres cmpt cB culm cfv cdm wcel vy cv vk cv vm cn vm cv cF cfv
      cB cres cmpt cfv cfv vy cv vj cv vm cn vm cv cF cfv cB cres cmpt cfv cfv
      cmin co cabs cfv vx cv clt wbr vy cB wral vk vj cv cuz cfv wral vj cn
      wrex vx crp wral vy cv vk cv cF cfv cfv vy cv vj cv cF cfv cfv cmin co
      cabs cfv vx cv clt wbr vy cB wral vk vj cv cuz cfv wral vj cn wrex vx
      crp wral cB cvv wcel cn cc cB cmap co vm cn vm cv cF cfv cB cres cmpt wf
      wa vx vy cB vj vk vm cn vm cv cF cfv cB cres cmpt c1 cvv cn nnuz c1 cz
      wcel cB cvv wcel cn cc cB cmap co vm cn vm cv cF cfv cB cres cmpt wf wa
      1z a1i cB cvv wcel cn cc cB cmap co vm cn vm cv cF cfv cB cres cmpt wf
      simpl cB cvv wcel cn cc cB cmap co vm cn vm cv cF cfv cB cres cmpt wf
      simpr ulmcau vy cv vk cv vm cn vm cv cF cfv cB cres cmpt cfv cfv vy cv
      vj cv vm cn vm cv cF cfv cB cres cmpt cfv cfv cmin co cabs cfv vx cv clt
      wbr vy cB wral vk vj cv cuz cfv wral vj cn wrex vy cv vk cv cF cfv cfv
      vy cv vj cv cF cfv cfv cmin co cabs cfv vx cv clt wbr vy cB wral vk vj
      cv cuz cfv wral vj cn wrex vx crp vy cv vk cv vm cn vm cv cF cfv cB cres
      cmpt cfv cfv vy cv vj cv vm cn vm cv cF cfv cB cres cmpt cfv cfv cmin co
      cabs cfv vx cv clt wbr vy cB wral vk vj cv cuz cfv wral vy cv vk cv cF
      cfv cfv vy cv vj cv cF cfv cfv cmin co cabs cfv vx cv clt wbr vy cB wral
      vk vj cv cuz cfv wral vj cn vj cv cn wcel vy cv vk cv vm cn vm cv cF cfv
      cB cres cmpt cfv cfv vy cv vj cv vm cn vm cv cF cfv cB cres cmpt cfv cfv
      cmin co cabs cfv vx cv clt wbr vy cB wral vy cv vk cv cF cfv cfv vy cv
      vj cv cF cfv cfv cmin co cabs cfv vx cv clt wbr vy cB wral vk vj cv cuz
      cfv vj cv cn wcel vk cv vj cv cuz cfv wcel wa vy cv vk cv vm cn vm cv cF
      cfv cB cres cmpt cfv cfv vy cv vj cv vm cn vm cv cF cfv cB cres cmpt cfv
      cfv cmin co cabs cfv vx cv clt wbr vy cv vk cv cF cfv cfv vy cv vj cv cF
      cfv cfv cmin co cabs cfv vx cv clt wbr vy cB vj cv cn wcel vk cv vj cv
      cuz cfv wcel wa vy cv cB wcel wa vy cv vk cv vm cn vm cv cF cfv cB cres
      cmpt cfv cfv vy cv vj cv vm cn vm cv cF cfv cB cres cmpt cfv cfv cmin co
      cabs cfv vy cv vk cv cF cfv cfv vy cv vj cv cF cfv cfv cmin co cabs cfv
      vx cv clt vj cv cn wcel vk cv vj cv cuz cfv wcel wa vy cv cB wcel wa vy
      cv vk cv vm cn vm cv cF cfv cB cres cmpt cfv cfv vy cv vj cv vm cn vm cv
      cF cfv cB cres cmpt cfv cfv cmin co vy cv vk cv cF cfv cfv vy cv vj cv
      cF cfv cfv cmin co cabs vj cv cn wcel vk cv vj cv cuz cfv wcel wa vy cv
      cB wcel wa vy cv vk cv vm cn vm cv cF cfv cB cres cmpt cfv cfv vy cv vk
      cv cF cfv cfv vy cv vj cv vm cn vm cv cF cfv cB cres cmpt cfv cfv vy cv
      vj cv cF cfv cfv cmin vj cv cn wcel vk cv vj cv cuz cfv wcel wa vy cv cB
      wcel wa cB vm cF vk cv vy cv vj cv cn wcel vk cv vj cv cuz cfv wcel wa
      vy cv cB wcel wa vj cv cn wcel vk cv vj cv cuz cfv wcel wa vk cv cn wcel
      vj cv cn wcel vk cv vj cv cuz cfv wcel wa vy cv cB wcel simpl c1 vk cv
      vj cv cn nnuz uztrn2 syl vj cv cn wcel vk cv vj cv cuz cfv wcel wa vy cv
      cB wcel simpr rmmbcafv vj cv cn wcel vk cv vj cv cuz cfv wcel wa vy cv
      cB wcel wa cB vm cF vj cv vy cv vj cv cn wcel vk cv vj cv cuz cfv wcel
      vy cv cB wcel simpll vj cv cn wcel vk cv vj cv cuz cfv wcel wa vy cv cB
      wcel simpr rmmbcafv oveq12d fveq2d breq1d ralbidva ralbidva rexbiia
      ralbii bitrdi syl $.
$}

${
  $d n x j k z $.
  $d n B $.
  $d n F $.
  $d x B $.
  $d x F $.
  $d j B $.
  $d j F $.
  $d k B $.
  $d k F $.
  $d z B $.
  $d z F $.
  rmmbdcau.1 $e |- ( ph -> B e. _V ) $.
  rmmbdcau.2 $e |- ( ph -> ( n e. NN |-> ( ( CC _D ( F ` n ) ) |` B ) ) : NN
    --> ( CC ^m B ) ) $.
  $( Uniform convergence is equivalent to the Cauchy criterion written
    directly with the original point values. $)
  rmmbdcau $p |- ( ph -> ( ( n e. NN |-> ( ( CC _D ( F ` n ) ) |` B ) ) e. dom
    ( ~~>u ` B ) <-> A. x e. RR+ E. j e. NN A. k e. ( ZZ>= ` j ) A. z e. B (
    abs ` ( ( ( CC _D ( F ` k ) ) ` z ) - ( ( CC _D ( F ` j ) ) ` z ) ) ) < x
    ) ) $=
    wph cB cvv wcel cn cc cB cmap co vn cn cc vn cv cF cfv cdv co cB cres cmpt
      wf wa vn cn cc vn cv cF cfv cdv co cB cres cmpt cB culm cfv cdm wcel vz
      cv cc vk cv cF cfv cdv co cfv vz cv cc vj cv cF cfv cdv co cfv cmin co
      cabs cfv vx cv clt wbr vz cB wral vk vj cv cuz cfv wral vj cn wrex vx
      crp wral wb wph cB cvv wcel cn cc cB cmap co vn cn cc vn cv cF cfv cdv
      co cB cres cmpt wf rmmbdcau.1 rmmbdcau.2 jca cB cvv wcel cn cc cB cmap
      co vn cn cc vn cv cF cfv cdv co cB cres cmpt wf wa vn cn cc vn cv cF cfv
      cdv co cB cres cmpt cB culm cfv cdm wcel vz cv vk cv vn cn cc vn cv cF
      cfv cdv co cB cres cmpt cfv cfv vz cv vj cv vn cn cc vn cv cF cfv cdv co
      cB cres cmpt cfv cfv cmin co cabs cfv vx cv clt wbr vz cB wral vk vj cv
      cuz cfv wral vj cn wrex vx crp wral vz cv cc vk cv cF cfv cdv co cfv vz
      cv cc vj cv cF cfv cdv co cfv cmin co cabs cfv vx cv clt wbr vz cB wral
      vk vj cv cuz cfv wral vj cn wrex vx crp wral cB cvv wcel cn cc cB cmap
      co vn cn cc vn cv cF cfv cdv co cB cres cmpt wf wa vx vz cB vj vk vn cn
      cc vn cv cF cfv cdv co cB cres cmpt c1 cvv cn nnuz c1 cz wcel cB cvv
      wcel cn cc cB cmap co vn cn cc vn cv cF cfv cdv co cB cres cmpt wf wa 1z
      a1i cB cvv wcel cn cc cB cmap co vn cn cc vn cv cF cfv cdv co cB cres
      cmpt wf simpl cB cvv wcel cn cc cB cmap co vn cn cc vn cv cF cfv cdv co
      cB cres cmpt wf simpr ulmcau vz cv vk cv vn cn cc vn cv cF cfv cdv co cB
      cres cmpt cfv cfv vz cv vj cv vn cn cc vn cv cF cfv cdv co cB cres cmpt
      cfv cfv cmin co cabs cfv vx cv clt wbr vz cB wral vk vj cv cuz cfv wral
      vj cn wrex vz cv cc vk cv cF cfv cdv co cfv vz cv cc vj cv cF cfv cdv co
      cfv cmin co cabs cfv vx cv clt wbr vz cB wral vk vj cv cuz cfv wral vj
      cn wrex vx crp vz cv vk cv vn cn cc vn cv cF cfv cdv co cB cres cmpt cfv
      cfv vz cv vj cv vn cn cc vn cv cF cfv cdv co cB cres cmpt cfv cfv cmin
      co cabs cfv vx cv clt wbr vz cB wral vk vj cv cuz cfv wral vz cv cc vk
      cv cF cfv cdv co cfv vz cv cc vj cv cF cfv cdv co cfv cmin co cabs cfv
      vx cv clt wbr vz cB wral vk vj cv cuz cfv wral vj cn vj cv cn wcel vz cv
      vk cv vn cn cc vn cv cF cfv cdv co cB cres cmpt cfv cfv vz cv vj cv vn
      cn cc vn cv cF cfv cdv co cB cres cmpt cfv cfv cmin co cabs cfv vx cv
      clt wbr vz cB wral vz cv cc vk cv cF cfv cdv co cfv vz cv cc vj cv cF
      cfv cdv co cfv cmin co cabs cfv vx cv clt wbr vz cB wral vk vj cv cuz
      cfv vj cv cn wcel vk cv vj cv cuz cfv wcel wa vz cv vk cv vn cn cc vn cv
      cF cfv cdv co cB cres cmpt cfv cfv vz cv vj cv vn cn cc vn cv cF cfv cdv
      co cB cres cmpt cfv cfv cmin co cabs cfv vx cv clt wbr vz cv cc vk cv cF
      cfv cdv co cfv vz cv cc vj cv cF cfv cdv co cfv cmin co cabs cfv vx cv
      clt wbr vz cB vj cv cn wcel vk cv vj cv cuz cfv wcel wa vz cv cB wcel wa
      vz cv vk cv vn cn cc vn cv cF cfv cdv co cB cres cmpt cfv cfv vz cv vj
      cv vn cn cc vn cv cF cfv cdv co cB cres cmpt cfv cfv cmin co cabs cfv vz
      cv cc vk cv cF cfv cdv co cfv vz cv cc vj cv cF cfv cdv co cfv cmin co
      cabs cfv vx cv clt vj cv cn wcel vk cv vj cv cuz cfv wcel wa vz cv cB
      wcel wa vz cv vk cv vn cn cc vn cv cF cfv cdv co cB cres cmpt cfv cfv vz
      cv vj cv vn cn cc vn cv cF cfv cdv co cB cres cmpt cfv cfv cmin co vz cv
      cc vk cv cF cfv cdv co cfv vz cv cc vj cv cF cfv cdv co cfv cmin co cabs
      vj cv cn wcel vk cv vj cv cuz cfv wcel wa vz cv cB wcel wa vz cv vk cv
      vn cn cc vn cv cF cfv cdv co cB cres cmpt cfv cfv vz cv cc vk cv cF cfv
      cdv co cfv vz cv vj cv vn cn cc vn cv cF cfv cdv co cB cres cmpt cfv cfv
      vz cv cc vj cv cF cfv cdv co cfv cmin vj cv cn wcel vk cv vj cv cuz cfv
      wcel wa vz cv cB wcel wa cB vn cF vk cv vz cv vj cv cn wcel vk cv vj cv
      cuz cfv wcel wa vz cv cB wcel wa vj cv cn wcel vk cv vj cv cuz cfv wcel
      wa vk cv cn wcel vj cv cn wcel vk cv vj cv cuz cfv wcel wa vz cv cB wcel
      simpl c1 vk cv vj cv cn nnuz uztrn2 syl vj cv cn wcel vk cv vj cv cuz
      cfv wcel wa vz cv cB wcel simpr rmmbcadv vj cv cn wcel vk cv vj cv cuz
      cfv wcel wa vz cv cB wcel wa cB vn cF vj cv vz cv vj cv cn wcel vk cv vj
      cv cuz cfv wcel vz cv cB wcel simpll vj cv cn wcel vk cv vj cv cuz cfv
      wcel wa vz cv cB wcel simpr rmmbcadv oveq12d fveq2d breq1d ralbidva
      ralbidva rexbiia ralbii bitrdi syl $.
$}

${
  $d n r $.
  $d n A $.
  $d n B $.
  $d n F $.
  $d r A $.
  $d r B $.
  $d r F $.
  rmmbdseq.1 $e |- ( ph -> F : NN --> { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1 )
    ^m A ) | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } ) $.
  rmmbdseq.2 $e |- ( ph -> B e. ~P A ) $.
  $( The derivative restrictions of a sequence of normalized holomorphic
    functions form a sequence of complex-valued maps. $)
  rmmbdseq $p |- ( ph -> ( n e. NN |-> ( ( CC _D ( F ` n ) ) |` B ) ) : NN -->
    ( CC ^m B ) ) $=
    wph cn cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs
      cmin ccom cbl cfv co cA cmap co crab cF wf cB cA cpw wcel cn cc cB cmap
      co vn cn cc vn cv cF cfv cdv co cB cres cmpt wf rmmbdseq.1 rmmbdseq.2 cn
      cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin
      ccom cbl cfv co cA cmap co crab cF wf cB cA cpw wcel wa vn cn cc vn cv
      cF cfv cdv co cB cres cc cB cmap co cn cc0 vr cv cfv cc0 wceq cA cc vr
      cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab
      cF wf cB cA cpw wcel wa vn cv cn wcel wa cc cB cc vn cv cF cfv cdv co cB
      cres cvv cA cpw cc cvv wcel cn cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co
      cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab cF wf cB
      cA cpw wcel wa vn cv cn wcel wa cnex a1i cn cc0 vr cv cfv cc0 wceq cA cc
      vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co
      crab cF wf cB cA cpw wcel vn cv cn wcel simplr cn cc0 vr cv cfv cc0 wceq
      cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA
      cmap co crab cF wf cB cA cpw wcel wa vn cv cn wcel wa cc vn cv cF cfv
      cdv co cdm cc cB cc vn cv cF cfv cdv co cc vn cv cF cfv cdv co cdm cc cc
      vn cv cF cfv cdv co wf cn cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm
      wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab cF wf cB cA
      cpw wcel wa vn cv cn wcel wa vn cv cF cfv dvfcn a1i cn cc0 vr cv cfv cc0
      wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co
      cA cmap co crab cF wf cB cA cpw wcel wa vn cv cn wcel wa cB cA cc vn cv
      cF cfv cdv co cdm cn cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss
      wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab cF wf cB cA cpw
      wcel wa vn cv cn wcel wa cB cA cpw wcel cB cA wss cn cc0 vr cv cfv cc0
      wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co
      cA cmap co crab cF wf cB cA cpw wcel vn cv cn wcel simplr cB cA elpwi
      syl cn cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1
      cabs cmin ccom cbl cfv co cA cmap co crab cF wf cB cA cpw wcel wa vn cv
      cn wcel wa cc0 vn cv cF cfv cfv cc0 wceq cA cc vn cv cF cfv cdv co cdm
      wss cn cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1
      cabs cmin ccom cbl cfv co cA cmap co crab cF wf cB cA cpw wcel wa vn cv
      cn wcel wa vn cv cF cfv cc0 c1 cabs cmin ccom cbl cfv co cA cmap co wcel
      cc0 vn cv cF cfv cfv cc0 wceq cA cc vn cv cF cfv cdv co cdm wss wa cn
      cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin
      ccom cbl cfv co cA cmap co crab cF wf cB cA cpw wcel wa vn cv cn wcel wa
      vn cv cF cfv cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0
      c1 cabs cmin ccom cbl cfv co cA cmap co crab wcel vn cv cF cfv cc0 c1
      cabs cmin ccom cbl cfv co cA cmap co wcel cc0 vn cv cF cfv cfv cc0 wceq
      cA cc vn cv cF cfv cdv co cdm wss wa wa cn cc0 vr cv cfv cc0 wceq cA cc
      vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co
      crab cF wf cB cA cpw wcel wa cn cc0 vr cv cfv cc0 wceq cA cc vr cv cdv
      co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab vn cv
      cF cn cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1
      cabs cmin ccom cbl cfv co cA cmap co crab cF wf cB cA cpw wcel simpl
      ffvelcdmda cA vn cv cF cfv vr rmmbnf sylib simprd simprd sstrd fssresd
      elmapdd fmpttd syl2anc $.
$}

${
  $d m F $.
  $d m D $.
  rmmbfseq.1 $e |- ( ph -> ( m e. NN |-> ( ( F ` m ) |` D ) ) ( ~~>u ` D ) ( G
    |` D ) ) $.
  $( A uniformly convergent sequence of restrictions is a sequence of complex
    maps on the restricted domain. $)
  rmmbfseq $p |- ( ph -> ( m e. NN |-> ( ( F ` m ) |` D ) ) : NN --> ( CC ^m D
    ) ) $=
    wph vm cn vm cv cF cfv cD cres cmpt cn wfn vm cn vm cv cF cfv cD cres cmpt
      cG cD cres cD culm cfv wbr cn cc cD cmap co vm cn vm cv cF cfv cD cres
      cmpt wf wph cn cvv vm cn vm cv cF cfv cD cres cmpt cn cvv vm cn vm cv cF
      cfv cD cres cmpt wf wph vm cn cvv vm cv cF cfv cD cres vm cn vm cv cF
      cfv cD cres cmpt vm cn vm cv cF cfv cD cres cmpt eqid vm cv cF cfv cD
      cres cvv wcel vm cv cn wcel vm cv cF cfv cD vm cv cF fvex resex a1i
      fmpti a1i ffnd rmmbfseq.1 cD vm cn vm cv cF cfv cD cres cmpt cG cD cres
      cn ulmf2 syl2anc $.
$}

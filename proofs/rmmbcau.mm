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
  $d A v $.
  $d A w $.
  $d A y $.
  $d A z $.
  $d B v $.
  $d B w $.
  $d B y $.
  $d B z $.
  $d v w $.
  $d v x $.
  $d v y $.
  $d v z $.
  $d w x $.
  $d w y $.
  $d w z $.
  $d x y $.
  $d x z $.
  $d y z $.
  rmws125.1 $e |- ( ph -> A e. _V ) $.
  rmws125.2 $e |- ( ph -> ( x e. NN |-> ( B |` A ) ) : NN --> ( CC ^m A ) ) $.
  rmws125.3 $e |- ( ( ( v e. NN /\ w e. ( ZZ>= ` v ) ) /\ y e. A ) -> ( ( ( x
    e. NN |-> ( B |` A ) ) ` w ) ` y ) = ( C ` y ) ) $.
  rmws125.4 $e |- ( ( ( v e. NN /\ w e. ( ZZ>= ` v ) ) /\ y e. A ) -> ( ( ( x
    e. NN |-> ( B |` A ) ) ` v ) ` y ) = ( .|| ` y ) ) $.
  $( Shared derivation using syl, jca, bitrdi, ulmcau, nnuz. $)
  rmws125 $p |- ( ph -> ( ( x e. NN |-> ( B |` A ) ) e. dom ( ~~>u ` A ) <->
    A. z e. RR+ E. v e. NN A. w e. ( ZZ>= ` v ) A. y e. A ( abs ` ( ( C ` y )
    - ( .|| ` y ) ) ) < z ) ) $=
    wph cA cvv wcel cn cc cA cmap co vx cn cB cA cres cmpt wf wa vx cn cB cA
      cres cmpt cA culm cfv cdm wcel vy cv cC cfv vy cv c.pa cfv cmin co cabs
      cfv vz cv clt wbr vy cA wral vw vv cv cuz cfv wral vv cn wrex vz crp
      wral wb wph cA cvv wcel cn cc cA cmap co vx cn cB cA cres cmpt wf
      rmws125.1 rmws125.2 jca cA cvv wcel cn cc cA cmap co vx cn cB cA cres
      cmpt wf wa vx cn cB cA cres cmpt cA culm cfv cdm wcel vy cv vw cv vx cn
      cB cA cres cmpt cfv cfv vy cv vv cv vx cn cB cA cres cmpt cfv cfv cmin
      co cabs cfv vz cv clt wbr vy cA wral vw vv cv cuz cfv wral vv cn wrex vz
      crp wral vy cv cC cfv vy cv c.pa cfv cmin co cabs cfv vz cv clt wbr vy
      cA wral vw vv cv cuz cfv wral vv cn wrex vz crp wral cA cvv wcel cn cc
      cA cmap co vx cn cB cA cres cmpt wf wa vz vy cA vv vw vx cn cB cA cres
      cmpt c1 cvv cn nnuz c1 cz wcel cA cvv wcel cn cc cA cmap co vx cn cB cA
      cres cmpt wf wa 1z a1i cA cvv wcel cn cc cA cmap co vx cn cB cA cres
      cmpt wf simpl cA cvv wcel cn cc cA cmap co vx cn cB cA cres cmpt wf
      simpr ulmcau vy cv vw cv vx cn cB cA cres cmpt cfv cfv vy cv vv cv vx cn
      cB cA cres cmpt cfv cfv cmin co cabs cfv vz cv clt wbr vy cA wral vw vv
      cv cuz cfv wral vv cn wrex vy cv cC cfv vy cv c.pa cfv cmin co cabs cfv
      vz cv clt wbr vy cA wral vw vv cv cuz cfv wral vv cn wrex vz crp vy cv
      vw cv vx cn cB cA cres cmpt cfv cfv vy cv vv cv vx cn cB cA cres cmpt
      cfv cfv cmin co cabs cfv vz cv clt wbr vy cA wral vw vv cv cuz cfv wral
      vy cv cC cfv vy cv c.pa cfv cmin co cabs cfv vz cv clt wbr vy cA wral vw
      vv cv cuz cfv wral vv cn vv cv cn wcel vy cv vw cv vx cn cB cA cres cmpt
      cfv cfv vy cv vv cv vx cn cB cA cres cmpt cfv cfv cmin co cabs cfv vz cv
      clt wbr vy cA wral vy cv cC cfv vy cv c.pa cfv cmin co cabs cfv vz cv
      clt wbr vy cA wral vw vv cv cuz cfv vv cv cn wcel vw cv vv cv cuz cfv
      wcel wa vy cv vw cv vx cn cB cA cres cmpt cfv cfv vy cv vv cv vx cn cB
      cA cres cmpt cfv cfv cmin co cabs cfv vz cv clt wbr vy cv cC cfv vy cv
      c.pa cfv cmin co cabs cfv vz cv clt wbr vy cA vv cv cn wcel vw cv vv cv
      cuz cfv wcel wa vy cv cA wcel wa vy cv vw cv vx cn cB cA cres cmpt cfv
      cfv vy cv vv cv vx cn cB cA cres cmpt cfv cfv cmin co cabs vy cv cC cfv
      vy cv c.pa cfv cmin co vz cv clt vv cv cn wcel vw cv vv cv cuz cfv wcel
      wa vy cv cA wcel wa vy cv vw cv vx cn cB cA cres cmpt cfv cfv vy cv cC
      cfv vy cv vv cv vx cn cB cA cres cmpt cfv cfv vy cv c.pa cfv cmin
      rmws125.3 rmws125.4 oveq12d rmfsx095 ralbidva ralbidva rexbiia ralbii
      bitrdi syl $.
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
    wph vm vy vx vk vj cB vm cv cF cfv vk cv cF cfv vj cv cF cfv rmmbfcau.1
      rmmbfcau.2 vj cv cn wcel vk cv vj cv cuz cfv wcel wa vy cv cB wcel wa cB
      vm cF vk cv vy cv vj cv cn wcel vk cv vj cv cuz cfv wcel wa vy cv cB
      wcel wa vj cv cn wcel vk cv vj cv cuz cfv wcel wa vk cv cn wcel vj cv cn
      wcel vk cv vj cv cuz cfv wcel wa vy cv cB wcel simpl c1 vk cv vj cv cn
      nnuz uztrn2 syl vj cv cn wcel vk cv vj cv cuz cfv wcel wa vy cv cB wcel
      simpr rmmbcafv vj cv cn wcel vk cv vj cv cuz cfv wcel wa vy cv cB wcel
      wa cB vm cF vj cv vy cv vj cv cn wcel vk cv vj cv cuz cfv wcel vy cv cB
      wcel simpll vj cv cn wcel vk cv vj cv cuz cfv wcel wa vy cv cB wcel
      simpr rmmbcafv rmws125 $.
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
    wph vn vz vx vk vj cB cc vn cv cF cfv cdv co cc vk cv cF cfv cdv co cc vj
      cv cF cfv cdv co rmmbdcau.1 rmmbdcau.2 vj cv cn wcel vk cv vj cv cuz cfv
      wcel wa vz cv cB wcel wa cB vn cF vk cv vz cv vj cv cn wcel vk cv vj cv
      cuz cfv wcel wa vz cv cB wcel wa vj cv cn wcel vk cv vj cv cuz cfv wcel
      wa vk cv cn wcel vj cv cn wcel vk cv vj cv cuz cfv wcel wa vz cv cB wcel
      simpl c1 vk cv vj cv cn nnuz uztrn2 syl vj cv cn wcel vk cv vj cv cuz
      cfv wcel wa vz cv cB wcel simpr rmmbcadv vj cv cn wcel vk cv vj cv cuz
      cfv wcel wa vz cv cB wcel wa cB vn cF vj cv vz cv vj cv cn wcel vk cv vj
      cv cuz cfv wcel vz cv cB wcel simpll vj cv cn wcel vk cv vj cv cuz cfv
      wcel wa vz cv cB wcel simpr rmmbcadv rmws125 $.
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
      cc0 vn cv cF cfv cfv cc0 wceq cA cc vn cv cF cfv cdv co cdm wss wa vn cv
      cF cfv cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1
      cabs cmin ccom cbl cfv co cA cmap co crab wcel cn cc0 vr cv cfv cc0 wceq
      cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA
      cmap co crab cF wf cB cA cpw wcel wa cn cc0 vr cv cfv cc0 wceq cA cc vr
      cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab
      vn cv cF cn cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0
      c1 cabs cmin ccom cbl cfv co cA cmap co crab cF wf cB cA cpw wcel simpl
      ffvelcdmda cA vn cv cF cfv vr rmmbnf rmfsx066 simprd sstrd fssresd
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

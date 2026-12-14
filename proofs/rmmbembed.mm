${
  $d f v $.
  $d f A $.
  $d f B $.
  $d v A $.
  $d v B $.
  $( Substitute the actual open image in the normalized embedding predicate.
    $)
  rmmbveq $p |- ( v = B -> ( ( v C_ ( 0 ( ball ` ( abs o. - ) ) 1 ) /\ 0 e. v
    /\ E. f ( f : A -1-1-onto-> v /\ A C_ dom ( CC _D f ) /\ v C_ dom ( CC _D
    `' f ) ) ) <-> ( B C_ ( 0 ( ball ` ( abs o. - ) ) 1 ) /\ 0 e. B /\ E. f (
    f : A -1-1-onto-> B /\ A C_ dom ( CC _D f ) /\ B C_ dom ( CC _D `' f ) ) )
    ) ) $=
    vv cv cB wceq vv cv cc0 c1 cabs cmin ccom cbl cfv co wss cB cc0 c1 cabs
      cmin ccom cbl cfv co wss cc0 vv cv wcel cc0 cB wcel cA vv cv vf cv wf1o
      cA cc vf cv cdv co cdm wss vv cv cc vf cv ccnv cdv co cdm wss w3a vf wex
      cA cB vf cv wf1o cA cc vf cv cdv co cdm wss cB cc vf cv ccnv cdv co cdm
      wss w3a vf wex vv cv cB cc0 c1 cabs cmin ccom cbl cfv co sseq1 vv cv cB
      cc0 eleq2 vv cv cB wceq cA vv cv vf cv wf1o cA cc vf cv cdv co cdm wss
      vv cv cc vf cv ccnv cdv co cdm wss w3a cA cB vf cv wf1o cA cc vf cv cdv
      co cdm wss cB cc vf cv ccnv cdv co cdm wss w3a vf vv cv cB wceq cA vv cv
      vf cv wf1o cA cB vf cv wf1o vv cv cc vf cv ccnv cdv co cdm wss cB cc vf
      cv ccnv cdv co cdm wss cA cc vf cv cdv co cdm wss vv cv cB cA vf cv
      f1oeq3 vv cv cB cc vf cv ccnv cdv co cdm sseq1 3anbi13d exbidv 3anbi123d
      $.
$}

${
  $d f v $.
  $d f A $.
  $d f B $.
  $d f F $.
  $d v A $.
  $d v B $.
  $d v F $.
  rmmbe.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmmbe.2 $e |- ( ph -> ( F : A -1-1-onto-> B /\ A C_ dom ( CC _D F ) /\ B C_
    dom ( CC _D `' F ) ) ) $.
  rmmbe.3 $e |- ( ph -> B C_ ( 0 ( ball ` ( abs o. - ) ) 1 ) ) $.
  rmmbe.4 $e |- ( ph -> 0 e. B ) $.
  $( An explicit biholomorphism to an open subset of the disk containing zero
    gives the existential target. $)
  rmmbexists $p |- ( ph -> E. v e. ( TopOpen ` CCfld ) ( v C_ ( 0 ( ball ` (
    abs o. - ) ) 1 ) /\ 0 e. v /\ E. f ( f : A -1-1-onto-> v /\ A C_ dom ( CC
    _D f ) /\ v C_ dom ( CC _D `' f ) ) ) ) $=
    wph vv cv cc0 c1 cabs cmin ccom cbl cfv co wss cc0 vv cv wcel cA vv cv vf
      cv wf1o cA cc vf cv cdv co cdm wss vv cv cc vf cv ccnv cdv co cdm wss
      w3a vf wex w3a cB cc0 c1 cabs cmin ccom cbl cfv co wss cc0 cB wcel cA cB
      vf cv wf1o cA cc vf cv cdv co cdm wss cB cc vf cv ccnv cdv co cdm wss
      w3a vf wex w3a vv cB ccnfld ctopn cfv vv cA cB vf rmmbveq wph cA cB cF
      rmmbe.2 rmanbhop wph cB cc0 c1 cabs cmin ccom cbl cfv co wss cc0 cB wcel
      cA cB vf cv wf1o cA cc vf cv cdv co cdm wss cB cc vf cv ccnv cdv co cdm
      wss w3a vf wex rmmbe.3 rmmbe.4 wph cA cB vf cF rmmbe.1 rmmbe.2 rmbhex
      3jca rspcedvdw $.
$}

${
  $d x ph $.
  $d x A $.
  $d x B $.
  $d x F $.
  $d x Z $.
  rmmbpro.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmmbpro.2 $e |- ( ph -> ( F : A -1-1-onto-> B /\ A C_ dom ( CC _D F ) /\ B
    C_ dom ( CC _D `' F ) ) ) $.
  rmmbpro.3 $e |- ( ph -> B C_ ( 0 ( ball ` ( abs o. - ) ) 1 ) ) $.
  rmmbpro.4 $e |- ( ph -> Z e. A ) $.
  $( Restrict the disk involution to the embedded image and compose it with
    the initial biholomorphism. $)
  rmmbprobh $p |- ( ph -> ( ( ( ( x e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> ( (
    ( F ` Z ) - x ) / ( 1 - ( ( * ` ( F ` Z ) ) x. x ) ) ) ) |` B ) o. F ) : A
    -1-1-onto-> ( ( x e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> ( ( ( F ` Z ) - x
    ) / ( 1 - ( ( * ` ( F ` Z ) ) x. x ) ) ) ) " B ) /\ A C_ dom ( CC _D ( ( (
    x e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> ( ( ( F ` Z ) - x ) / ( 1 - ( ( *
    ` ( F ` Z ) ) x. x ) ) ) ) |` B ) o. F ) ) /\ ( ( x e. ( 0 ( ball ` ( abs
    o. - ) ) 1 ) |-> ( ( ( F ` Z ) - x ) / ( 1 - ( ( * ` ( F ` Z ) ) x. x ) )
    ) ) " B ) C_ dom ( CC _D `' ( ( ( x e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |->
    ( ( ( F ` Z ) - x ) / ( 1 - ( ( * ` ( F ` Z ) ) x. x ) ) ) ) |` B ) o. F )
    ) ) ) $=
    wph cA cB vx cc0 c1 cabs cmin ccom cbl cfv co cZ cF cfv vx cv cmin co c1
      cZ cF cfv ccj cfv vx cv cmul co cmin co cdiv co cmpt cB cima cF vx cc0
      c1 cabs cmin ccom cbl cfv co cZ cF cfv vx cv cmin co c1 cZ cF cfv ccj
      cfv vx cv cmul co cmin co cdiv co cmpt cB cres rmmbpro.2 wph cc0 c1 cabs
      cmin ccom cbl cfv co cc0 c1 cabs cmin ccom cbl cfv co cB vx cc0 c1 cabs
      cmin ccom cbl cfv co cZ cF cfv vx cv cmin co c1 cZ cF cfv ccj cfv vx cv
      cmul co cmin co cdiv co cmpt wph vx cZ cF cfv wph cB cc0 c1 cabs cmin
      ccom cbl cfv co cZ cF cfv rmmbpro.3 wph cA cB cZ cF wph cA cB cF wf1o cA
      cB cF wf wph cA cB cF wf1o cA cc cF cdv co cdm wss cB cc cF ccnv cdv co
      cdm wss rmmbpro.2 simp1d cA cB cF f1of syl rmmbpro.4 ffvelcdmd sseldd
      rmanmob rmmbpro.3 wph cA cB cF rmmbpro.2 rmanbhop rmanbhres rmanbhco $.
  $( The normalized biholomorphism sends the prescribed point Z to zero. $)
  rmmbmark $p |- ( ph -> ( ( ( ( x e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> ( (
    ( F ` Z ) - x ) / ( 1 - ( ( * ` ( F ` Z ) ) x. x ) ) ) ) |` B ) o. F ) ` Z
    ) = 0 ) $=
    wph cZ vx cc0 c1 cabs cmin ccom cbl cfv co cZ cF cfv vx cv cmin co c1 cZ
      cF cfv ccj cfv vx cv cmul co cmin co cdiv co cmpt cB cres cF ccom cfv cZ
      cF cfv vx cc0 c1 cabs cmin ccom cbl cfv co cZ cF cfv vx cv cmin co c1 cZ
      cF cfv ccj cfv vx cv cmul co cmin co cdiv co cmpt cB cres cfv cZ cF cfv
      vx cc0 c1 cabs cmin ccom cbl cfv co cZ cF cfv vx cv cmin co c1 cZ cF cfv
      ccj cfv vx cv cmul co cmin co cdiv co cmpt cfv cc0 wph cA cB cZ vx cc0
      c1 cabs cmin ccom cbl cfv co cZ cF cfv vx cv cmin co c1 cZ cF cfv ccj
      cfv vx cv cmul co cmin co cdiv co cmpt cB cres cF wph cA cB cF wf1o cA
      cB cF wf wph cA cB cF wf1o cA cc cF cdv co cdm wss cB cc cF ccnv cdv co
      cdm wss rmmbpro.2 simp1d cA cB cF f1of syl rmmbpro.4 fvco3d wph cZ cF
      cfv cB vx cc0 c1 cabs cmin ccom cbl cfv co cZ cF cfv vx cv cmin co c1 cZ
      cF cfv ccj cfv vx cv cmul co cmin co cdiv co cmpt wph cA cB cZ cF wph cA
      cB cF wf1o cA cB cF wf wph cA cB cF wf1o cA cc cF cdv co cdm wss cB cc
      cF ccnv cdv co cdm wss rmmbpro.2 simp1d cA cB cF f1of syl rmmbpro.4
      ffvelcdmd fvresd wph vx cZ cF cfv wph cB cc0 c1 cabs cmin ccom cbl cfv
      co cZ cF cfv rmmbpro.3 wph cA cB cZ cF wph cA cB cF wf1o cA cB cF wf wph
      cA cB cF wf1o cA cc cF cdv co cdm wss cB cc cF ccnv cdv co cdm wss
      rmmbpro.2 simp1d cA cB cF f1of syl rmmbpro.4 ffvelcdmd sseldd rmanmob0
      3eqtrd $.
  $d f A $.
  $d f B $.
  $d f F $.
  $d f Z $.
  $d f x $.
  $d v A $.
  $d v B $.
  $d v F $.
  $d v Z $.
  $d v x $.
  $d f v $.
  $( Any biholomorphic image in the disk can be normalized at the chosen
    point. $)
  rmmbnorm $p |- ( ph -> E. v e. ( TopOpen ` CCfld ) ( v C_ ( 0 ( ball ` ( abs
    o. - ) ) 1 ) /\ 0 e. v /\ E. f ( f : A -1-1-onto-> v /\ A C_ dom ( CC _D f
    ) /\ v C_ dom ( CC _D `' f ) ) ) ) $=
    wph vv cA vx cc0 c1 cabs cmin ccom cbl cfv co cZ cF cfv vx cv cmin co c1
      cZ cF cfv ccj cfv vx cv cmul co cmin co cdiv co cmpt cB cima vf vx cc0
      c1 cabs cmin ccom cbl cfv co cZ cF cfv vx cv cmin co c1 cZ cF cfv ccj
      cfv vx cv cmul co cmin co cdiv co cmpt cB cres cF ccom rmmbpro.1 wph vx
      cA cB cF cZ rmmbpro.1 rmmbpro.2 rmmbpro.3 rmmbpro.4 rmmbprobh wph cc0 c1
      cabs cmin ccom cbl cfv co cc0 c1 cabs cmin ccom cbl cfv co vx cc0 c1
      cabs cmin ccom cbl cfv co cZ cF cfv vx cv cmin co c1 cZ cF cfv ccj cfv
      vx cv cmul co cmin co cdiv co cmpt cB wph vx cZ cF cfv wph cB cc0 c1
      cabs cmin ccom cbl cfv co cZ cF cfv rmmbpro.3 wph cA cB cZ cF wph cA cB
      cF wf1o cA cB cF wf wph cA cB cF wf1o cA cc cF cdv co cdm wss cB cc cF
      ccnv cdv co cdm wss rmmbpro.2 simp1d cA cB cF f1of syl rmmbpro.4
      ffvelcdmd sseldd rmanmobf fimassd wph cZ vx cc0 c1 cabs cmin ccom cbl
      cfv co cZ cF cfv vx cv cmin co c1 cZ cF cfv ccj cfv vx cv cmul co cmin
      co cdiv co cmpt cB cres cF ccom cfv cc0 vx cc0 c1 cabs cmin ccom cbl cfv
      co cZ cF cfv vx cv cmin co c1 cZ cF cfv ccj cfv vx cv cmul co cmin co
      cdiv co cmpt cB cima wph vx cA cB cF cZ rmmbpro.1 rmmbpro.2 rmmbpro.3
      rmmbpro.4 rmmbmark wph cA vx cc0 c1 cabs cmin ccom cbl cfv co cZ cF cfv
      vx cv cmin co c1 cZ cF cfv ccj cfv vx cv cmul co cmin co cdiv co cmpt cB
      cima cZ vx cc0 c1 cabs cmin ccom cbl cfv co cZ cF cfv vx cv cmin co c1
      cZ cF cfv ccj cfv vx cv cmul co cmin co cdiv co cmpt cB cres cF ccom wph
      cA vx cc0 c1 cabs cmin ccom cbl cfv co cZ cF cfv vx cv cmin co c1 cZ cF
      cfv ccj cfv vx cv cmul co cmin co cdiv co cmpt cB cima vx cc0 c1 cabs
      cmin ccom cbl cfv co cZ cF cfv vx cv cmin co c1 cZ cF cfv ccj cfv vx cv
      cmul co cmin co cdiv co cmpt cB cres cF ccom wf1o cA vx cc0 c1 cabs cmin
      ccom cbl cfv co cZ cF cfv vx cv cmin co c1 cZ cF cfv ccj cfv vx cv cmul
      co cmin co cdiv co cmpt cB cima vx cc0 c1 cabs cmin ccom cbl cfv co cZ
      cF cfv vx cv cmin co c1 cZ cF cfv ccj cfv vx cv cmul co cmin co cdiv co
      cmpt cB cres cF ccom wf wph cA vx cc0 c1 cabs cmin ccom cbl cfv co cZ cF
      cfv vx cv cmin co c1 cZ cF cfv ccj cfv vx cv cmul co cmin co cdiv co
      cmpt cB cima vx cc0 c1 cabs cmin ccom cbl cfv co cZ cF cfv vx cv cmin co
      c1 cZ cF cfv ccj cfv vx cv cmul co cmin co cdiv co cmpt cB cres cF ccom
      wf1o cA cc vx cc0 c1 cabs cmin ccom cbl cfv co cZ cF cfv vx cv cmin co
      c1 cZ cF cfv ccj cfv vx cv cmul co cmin co cdiv co cmpt cB cres cF ccom
      cdv co cdm wss vx cc0 c1 cabs cmin ccom cbl cfv co cZ cF cfv vx cv cmin
      co c1 cZ cF cfv ccj cfv vx cv cmul co cmin co cdiv co cmpt cB cima cc vx
      cc0 c1 cabs cmin ccom cbl cfv co cZ cF cfv vx cv cmin co c1 cZ cF cfv
      ccj cfv vx cv cmul co cmin co cdiv co cmpt cB cres cF ccom ccnv cdv co
      cdm wss wph vx cA cB cF cZ rmmbpro.1 rmmbpro.2 rmmbpro.3 rmmbpro.4
      rmmbprobh simp1d cA vx cc0 c1 cabs cmin ccom cbl cfv co cZ cF cfv vx cv
      cmin co c1 cZ cF cfv ccj cfv vx cv cmul co cmin co cdiv co cmpt cB cima
      vx cc0 c1 cabs cmin ccom cbl cfv co cZ cF cfv vx cv cmin co c1 cZ cF cfv
      ccj cfv vx cv cmul co cmin co cdiv co cmpt cB cres cF ccom f1of syl
      rmmbpro.4 ffvelcdmd eqeltrrd rmmbexists $.
$}

${
  rmmbscale.1 $e |- ( ph -> X e. CC ) $.
  rmmbscale.2 $e |- ( ph -> C e. CC ) $.
  rmmbscale.3 $e |- ( ph -> R e. RR+ ) $.
  rmmbscale.4 $e |- ( ph -> R <_ ( abs ` ( X - C ) ) ) $.
  $( A positive lower bound on the distance from C excludes C. $)
  rmmbaway $p |- ( ph -> X e. ( CC \ { C } ) ) $=
    wph cX cc cC rmmbscale.1 wph cX cC rmmbscale.1 rmmbscale.2 wph cX cC cmin
      co cc0 wne cc0 cX cC cmin co cabs cfv clt wbr wph cX cC cmin co cabs cfv
      wph cX cC cmin co cabs cfv cR wph cX cC cmin co wph cX cC rmmbscale.1
      rmmbscale.2 subcld abscld rmmbscale.3 rmmbscale.4 rpgecld rpgt0d wph cX
      cC cmin co cc wcel cX cC cmin co cc0 wne cc0 cX cC cmin co cabs cfv clt
      wbr wb wph cX cC rmmbscale.1 rmmbscale.2 subcld cX cC cmin co absgt0 syl
      mpbird subne0ad eldifsnd $.
  $( Scaling by half the omitted radius puts the reciprocal strictly inside
    the disk, even on the boundary of the omitted ball. $)
  rmmbscale $p |- ( ph -> ( ( R / 2 ) / ( X - C ) ) e. ( 0 ( ball ` ( abs o. -
    ) ) 1 ) ) $=
    wph cR c2 cdiv co cX cC cmin co cdiv co cc wcel cR c2 cdiv co cX cC cmin
      co cdiv co cabs cfv c1 clt wbr wa cR c2 cdiv co cX cC cmin co cdiv co
      cc0 c1 cabs cmin ccom cbl cfv co wcel wph cR c2 cdiv co cX cC cmin co
      cdiv co cc wcel cR c2 cdiv co cX cC cmin co cdiv co cabs cfv c1 clt wbr
      wph cR c2 cdiv co cX cC cmin co wph cR c2 cdiv co wph cR rmmbscale.3
      rphalfcld rpcnd wph cX cC rmmbscale.1 rmmbscale.2 subcld wph cX cC cmin
      co cc0 wne cc0 cX cC cmin co cabs cfv clt wbr wph cX cC cmin co cabs cfv
      wph cX cC cmin co cabs cfv cR wph cX cC cmin co wph cX cC rmmbscale.1
      rmmbscale.2 subcld abscld rmmbscale.3 rmmbscale.4 rpgecld rpgt0d wph cX
      cC cmin co cc wcel cX cC cmin co cc0 wne cc0 cX cC cmin co cabs cfv clt
      wbr wb wph cX cC rmmbscale.1 rmmbscale.2 subcld cX cC cmin co absgt0 syl
      mpbird divcld wph cR c2 cdiv co cX cC cmin co cdiv co cabs cfv cR c2
      cdiv co cX cC cmin co cabs cfv cdiv co c1 clt wph cR c2 cdiv co cX cC
      cmin co cdiv co cabs cfv cR c2 cdiv co cabs cfv cX cC cmin co cabs cfv
      cdiv co cR c2 cdiv co cX cC cmin co cabs cfv cdiv co wph cR c2 cdiv co
      cX cC cmin co wph cR c2 cdiv co wph cR rmmbscale.3 rphalfcld rpcnd wph
      cX cC rmmbscale.1 rmmbscale.2 subcld wph cX cC cmin co cc0 wne cc0 cX cC
      cmin co cabs cfv clt wbr wph cX cC cmin co cabs cfv wph cX cC cmin co
      cabs cfv cR wph cX cC cmin co wph cX cC rmmbscale.1 rmmbscale.2 subcld
      abscld rmmbscale.3 rmmbscale.4 rpgecld rpgt0d wph cX cC cmin co cc wcel
      cX cC cmin co cc0 wne cc0 cX cC cmin co cabs cfv clt wbr wb wph cX cC
      rmmbscale.1 rmmbscale.2 subcld cX cC cmin co absgt0 syl mpbird absdivd
      wph cR c2 cdiv co cabs cfv cR c2 cdiv co cX cC cmin co cabs cfv cdiv wph
      cR c2 cdiv co crp wcel cR c2 cdiv co cabs cfv cR c2 cdiv co wceq wph cR
      rmmbscale.3 rphalfcld cR c2 cdiv co rpabsid syl oveq1d eqtrd wph cR c2
      cdiv co cX cC cmin co cabs cfv cdiv co c1 clt wbr cR c2 cdiv co cX cC
      cmin co cabs cfv c1 cmul co clt wbr wph cR c2 cdiv co cX cC cmin co cabs
      cfv cX cC cmin co cabs cfv c1 cmul co clt wph cR c2 cdiv co cR cX cC
      cmin co cabs cfv wph cR c2 cdiv co wph cR rmmbscale.3 rphalfcld rpred
      wph cR rmmbscale.3 rpred wph cX cC cmin co wph cX cC rmmbscale.1
      rmmbscale.2 subcld abscld wph cR rmmbscale.3 rphalfltd rmmbscale.4
      ltletrd wph cX cC cmin co cabs cfv c1 cmul co cX cC cmin co cabs cfv wph
      cX cC cmin co cabs cfv wph cX cC cmin co cabs cfv wph cX cC cmin co wph
      cX cC rmmbscale.1 rmmbscale.2 subcld abscld recnd mulridd eqcomd breqtrd
      wph cR c2 cdiv co c1 cX cC cmin co cabs cfv wph cR c2 cdiv co wph cR
      rmmbscale.3 rphalfcld rpred wph 1red wph cX cC cmin co cabs cfv cR wph
      cX cC cmin co wph cX cC rmmbscale.1 rmmbscale.2 subcld abscld
      rmmbscale.3 rmmbscale.4 rpgecld ltdivmuld mpbird eqbrtrd jca cR c2 cdiv
      co cX cC cmin co cdiv co rmdkbel sylibr $.
  $d y ph $.
  $d y X $.
  $d y C $.
  $d y R $.
  $( Evaluation of the translated reciprocal under the same lower bound. $)
  rmmbscalefv $p |- ( ph -> ( ( y e. ( CC \ { C } ) |-> ( ( R / 2 ) / ( y - C
    ) ) ) ` X ) e. ( 0 ( ball ` ( abs o. - ) ) 1 ) ) $=
    wph cX vy cc cC csn cdif cR c2 cdiv co vy cv cC cmin co cdiv co cmpt cfv
      cR c2 cdiv co cX cC cmin co cdiv co cc0 c1 cabs cmin ccom cbl cfv co wph
      vy cX cR c2 cdiv co vy cv cC cmin co cdiv co cR c2 cdiv co cX cC cmin co
      cdiv co cc cC csn cdif vy cc cC csn cdif cR c2 cdiv co vy cv cC cmin co
      cdiv co cmpt cc vy cc cC csn cdif cR c2 cdiv co vy cv cC cmin co cdiv co
      cmpt eqid vy cv cX wceq vy cv cC cmin co cX cC cmin co cR c2 cdiv co
      cdiv vy cv cX cC cmin oveq1 oveq2d wph cC cR cX rmmbscale.1 rmmbscale.2
      rmmbscale.3 rmmbscale.4 rmmbaway wph cR c2 cdiv co cX cC cmin co wph cR
      c2 cdiv co wph cR rmmbscale.3 rphalfcld rpcnd wph cX cC rmmbscale.1
      rmmbscale.2 subcld wph cX cC cmin co cc0 wne cc0 cX cC cmin co cabs cfv
      clt wbr wph cX cC cmin co cabs cfv wph cX cC cmin co cabs cfv cR wph cX
      cC cmin co wph cX cC rmmbscale.1 rmmbscale.2 subcld abscld rmmbscale.3
      rmmbscale.4 rpgecld rpgt0d wph cX cC cmin co cc wcel cX cC cmin co cc0
      wne cc0 cX cC cmin co cabs cfv clt wbr wb wph cX cC rmmbscale.1
      rmmbscale.2 subcld cX cC cmin co absgt0 syl mpbird divcld fvmptd3 wph cC
      cR cX rmmbscale.1 rmmbscale.2 rmmbscale.3 rmmbscale.4 rmmbscale eqeltrd
      $.
$}

${
  $d x ph $.
  $d x A $.
  $d x H $.
  $d x C $.
  $d x R $.
  $d y ph $.
  $d y A $.
  $d y H $.
  $d y C $.
  $d y R $.
  $d x y $.
  rmmbbound.1 $e |- ( ph -> H : A --> CC ) $.
  rmmbbound.2 $e |- ( ph -> C e. CC ) $.
  rmmbbound.3 $e |- ( ph -> R e. RR+ ) $.
  rmmbbound.4 $e |- ( ( ph /\ x e. A ) -> R <_ ( abs ` ( ( H ` x ) - C ) ) )
    $.
  $( The whole image of H avoids the center of the omitted ball. $)
  rmmbexcl $p |- ( ph -> ran H C_ ( CC \ { C } ) ) $=
    wph cH cA wfn vx cv cH cfv cc cC csn cdif wcel vx cA wral cH crn cc cC csn
      cdif wss wph cA cc cH rmmbbound.1 ffnd wph vx cv cH cfv cc cC csn cdif
      wcel vx cA wph vx cv cA wcel wa cC cR vx cv cH cfv wph vx cv cA wcel wa
      cA cc vx cv cH wph cA cc cH wf vx cv cA wcel rmmbbound.1 adantr wph vx
      cv cA wcel simpr ffvelcdmd wph cC cc wcel vx cv cA wcel rmmbbound.2
      adantr wph cR crp wcel vx cv cA wcel rmmbbound.3 adantr rmmbbound.4
      rmmbaway ralrimiva vx cA cc cC csn cdif cH fnfvrnss syl2anc $.
  $( The image of the scaled reciprocal lies in the open unit disk. $)
  rmmbbound $p |- ( ph -> ( ( y e. ( CC \ { C } ) |-> ( ( R / 2 ) / ( y - C )
    ) ) " ran H ) C_ ( 0 ( ball ` ( abs o. - ) ) 1 ) ) $=
    wph vy cc cC csn cdif cR c2 cdiv co vy cv cC cmin co cdiv co cmpt cH crn
      cima vy cc cC csn cdif cR c2 cdiv co vy cv cC cmin co cdiv co cmpt cH
      ccom crn cc0 c1 cabs cmin ccom cbl cfv co vy cc cC csn cdif cR c2 cdiv
      co vy cv cC cmin co cdiv co cmpt cH rnco2 wph vy cc cC csn cdif cR c2
      cdiv co vy cv cC cmin co cdiv co cmpt cH ccom cA wfn vx cv vy cc cC csn
      cdif cR c2 cdiv co vy cv cC cmin co cdiv co cmpt cH ccom cfv cc0 c1 cabs
      cmin ccom cbl cfv co wcel vx cA wral vy cc cC csn cdif cR c2 cdiv co vy
      cv cC cmin co cdiv co cmpt cH ccom crn cc0 c1 cabs cmin ccom cbl cfv co
      wss wph cA cc cc0 csn cdif vy cc cC csn cdif cR c2 cdiv co vy cv cC cmin
      co cdiv co cmpt cH ccom wph cA cc cC csn cdif cc cc0 csn cdif vy cc cC
      csn cdif cR c2 cdiv co vy cv cC cmin co cdiv co cmpt cH wph vy cC cR c2
      cdiv co rmmbbound.2 wph cR c2 cdiv co wph cR rmmbbound.3 rphalfcld rpcnd
      wph cR c2 cdiv co wph cR rmmbbound.3 rphalfcld rpne0d rmmbkf wph cA cc
      cC csn cdif cH wf cA cH crn cH wf wph cA cc cH wf cA cH crn cH wf
      rmmbbound.1 cA cc cH ffrn syl wph cA cc cC csn cdif cH wph vx cA cC cR
      cH rmmbbound.1 rmmbbound.2 rmmbbound.3 rmmbbound.4 rmmbexcl ffrnbd
      mpbird fcod ffnd wph vx cv vy cc cC csn cdif cR c2 cdiv co vy cv cC cmin
      co cdiv co cmpt cH ccom cfv cc0 c1 cabs cmin ccom cbl cfv co wcel vx cA
      wph vx cv cA wcel wa vx cv vy cc cC csn cdif cR c2 cdiv co vy cv cC cmin
      co cdiv co cmpt cH ccom cfv vx cv cH cfv vy cc cC csn cdif cR c2 cdiv co
      vy cv cC cmin co cdiv co cmpt cfv cc0 c1 cabs cmin ccom cbl cfv co wph
      vx cv cA wcel wa cA cc vx cv vy cc cC csn cdif cR c2 cdiv co vy cv cC
      cmin co cdiv co cmpt cH wph cA cc cH wf vx cv cA wcel rmmbbound.1 adantr
      wph vx cv cA wcel simpr fvco3d wph vx cv cA wcel wa vy cC cR vx cv cH
      cfv wph vx cv cA wcel wa cA cc vx cv cH wph cA cc cH wf vx cv cA wcel
      rmmbbound.1 adantr wph vx cv cA wcel simpr ffvelcdmd wph cC cc wcel vx
      cv cA wcel rmmbbound.2 adantr wph cR crp wcel vx cv cA wcel rmmbbound.3
      adantr rmmbbound.4 rmmbscalefv eqeltrd ralrimiva vx cA cc0 c1 cabs cmin
      ccom cbl cfv co vy cc cC csn cdif cR c2 cdiv co vy cv cC cmin co cdiv co
      cmpt cH ccom fnfvrnss syl2anc eqsstrrid $.
$}

${
  $d x ph $.
  $d x A $.
  $d x C $.
  $d x H $.
  $d x R $.
  $d x Z $.
  $d y ph $.
  $d y A $.
  $d y C $.
  $d y H $.
  $d y R $.
  $d y Z $.
  $d z ph $.
  $d z A $.
  $d z C $.
  $d z H $.
  $d z R $.
  $d z Z $.
  $d x y z $.
  rmmbemb.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmmbemb.2 $e |- ( ph -> H : A -1-1-> CC ) $.
  rmmbemb.3 $e |- ( ph -> A C_ dom ( CC _D H ) ) $.
  rmmbemb.4 $e |- ( ph -> ran H e. ( TopOpen ` CCfld ) ) $.
  rmmbemb.5 $e |- ( ph -> ran H C_ dom ( CC _D `' H ) ) $.
  rmmbemb.6 $e |- ( ph -> Z e. A ) $.
  rmmbemb.7 $e |- ( ph -> C e. CC ) $.
  rmmbemb.8 $e |- ( ph -> R e. RR+ ) $.
  rmmbemb.9 $e |- ( ( ph /\ x e. A ) -> R <_ ( abs ` ( ( H ` x ) - C ) ) ) $.
  $( Restrict the translated reciprocal to the image of H to obtain a
    biholomorphic embedding with bounded image. $)
  rmmbembbh $p |- ( ph -> ( ( ( ( y e. ( CC \ { C } ) |-> ( ( R / 2 ) / ( y -
    C ) ) ) |` ran H ) o. H ) : A -1-1-onto-> ( ( y e. ( CC \ { C } ) |-> ( (
    R / 2 ) / ( y - C ) ) ) " ran H ) /\ A C_ dom ( CC _D ( ( ( y e. ( CC \ {
    C } ) |-> ( ( R / 2 ) / ( y - C ) ) ) |` ran H ) o. H ) ) /\ ( ( y e. ( CC
    \ { C } ) |-> ( ( R / 2 ) / ( y - C ) ) ) " ran H ) C_ dom ( CC _D `' ( (
    ( y e. ( CC \ { C } ) |-> ( ( R / 2 ) / ( y - C ) ) ) |` ran H ) o. H ) )
    ) ) $=
    wph cA cH crn vy cc cC csn cdif cR c2 cdiv co vy cv cC cmin co cdiv co
      cmpt cH crn cima cH vy cc cC csn cdif cR c2 cdiv co vy cv cC cmin co
      cdiv co cmpt cH crn cres wph cA cH crn cH wf1o cA cc cH cdv co cdm wss
      cH crn cc cH ccnv cdv co cdm wss wph cA cc cH wf1 cA cH crn cH wf1o
      rmmbemb.2 cA cc cH f1f1orn syl rmmbemb.3 rmmbemb.5 3jca wph cc cC csn
      cdif cc cc0 csn cdif cH crn vy cc cC csn cdif cR c2 cdiv co vy cv cC
      cmin co cdiv co cmpt wph vy cC cR c2 cdiv co rmmbemb.7 wph cR c2 cdiv co
      wph cR rmmbemb.8 rphalfcld rpcnd wph cR c2 cdiv co wph cR rmmbemb.8
      rphalfcld rpne0d rmmbkbh wph vx cA cC cR cH wph cA cc cH wf1 cA cc cH wf
      rmmbemb.2 cA cc cH f1f syl rmmbemb.7 rmmbemb.8 rmmbemb.9 rmmbexcl
      rmmbemb.4 rmanbhres rmanbhco $.
  $d f A $.
  $d f H $.
  $d f C $.
  $d f R $.
  $d f Z $.
  $d f y $.
  $d v A $.
  $d v H $.
  $d v C $.
  $d v R $.
  $d v Z $.
  $d v y $.
  $d f v $.
  $( An open source admitting the specified root embedding and an omitted ball
    has a biholomorphic image that is open, contains zero and lies in the unit
    disk. $)
  rmmbembed $p |- ( ph -> E. v e. ( TopOpen ` CCfld ) ( v C_ ( 0 ( ball ` (
    abs o. - ) ) 1 ) /\ 0 e. v /\ E. f ( f : A -1-1-onto-> v /\ A C_ dom ( CC
    _D f ) /\ v C_ dom ( CC _D `' f ) ) ) ) $=
    wph vv cA vy cc cC csn cdif cR c2 cdiv co vy cv cC cmin co cdiv co cmpt cH
      crn cima vf vy cc cC csn cdif cR c2 cdiv co vy cv cC cmin co cdiv co
      cmpt cH crn cres cH ccom cZ rmmbemb.1 wph vx vy cA cC cR cH cZ rmmbemb.1
      rmmbemb.2 rmmbemb.3 rmmbemb.4 rmmbemb.5 rmmbemb.6 rmmbemb.7 rmmbemb.8
      rmmbemb.9 rmmbembbh wph vx vy cA cC cR cH wph cA cc cH wf1 cA cc cH wf
      rmmbemb.2 cA cc cH f1f syl rmmbemb.7 rmmbemb.8 rmmbemb.9 rmmbbound
      rmmbemb.6 rmmbnorm $.
$}

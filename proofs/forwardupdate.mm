${
  $d x ph $.
  $d x R $.
  $d x C $.
  rmanstepb.1 $e |- ( ph -> R e. RR ) $.
  rmanstepb.2 $e |- ( ph -> 0 < R ) $.
  rmanstepb.3 $e |- ( ph -> R < 1 ) $.
  rmanstepb.4 $e |- ( ph -> C e. CC ) $.
  rmanstepb.5 $e |- ( ph -> ( abs ` C ) = 1 ) $.
  rmanstepq.1 $e |- ( ph -> Q : B --> ( 0 ( ball ` ( abs o. - ) ) 1 ) ) $.
  rmanstepq.2 $e |- ( ph -> B C_ dom ( CC _D Q ) ) $.
  rmanstepq.3 $e |- ( ph -> ( Q ` 0 ) = 0 ) $.
  rmanstepq.4 $e |- ( ph -> ( ( x e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> ( x
    x. ( ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) - ( C x. x ) ) / ( 1 - ( ( (
    2 x. ( sqrt ` R ) ) / ( 1 + R ) ) x. ( C x. x ) ) ) ) ) ) o. Q ) = ( _I |`
    B ) ) $.
  rmanstepq.o $e |- ( ph -> 0 e. B ) $.
  $( A holomorphic right inverse branch of the explicit Blaschke map fixing
    zero has derivative reciprocal to its radial factor. $)
  rmanstepq $p |- ( ph -> ( ( CC _D Q ) ` 0 ) = ( 1 / ( ( 2 x. ( sqrt ` R ) )
    / ( 1 + R ) ) ) ) $=
    wph cB cc0 c1 cabs cmin ccom cbl cfv co c2 cR csqrt cfv cmul co c1 cR
      caddc co cdiv co cc0 c1 cabs cmin ccom cbl cfv co cQ vx cc0 c1 cabs cmin
      ccom cbl cfv co vx cv c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC
      vx cv cmul co cmin co c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co
      cC vx cv cmul co cmul co cmin co cdiv co cmul co cmpt cc0 rmanstepq.1
      wph vx cC c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co wph cR
      rmanstepb.1 rmanstepb.2 rmanstepb.3 rmrtre wph c2 cR csqrt cfv cmul co
      c1 cR caddc co cdiv co wph cR rmanstepb.1 rmanstepb.2 rmanstepb.3 rmrtrp
      rpge0d wph cR rmanstepb.1 rmanstepb.2 rmanstepb.3 rmrate rmanstepb.4
      rmanstepb.5 rmblf rmanstepq.2 wph vx cC c2 cR csqrt cfv cmul co c1 cR
      caddc co cdiv co wph cR rmanstepb.1 rmanstepb.2 rmanstepb.3 rmrtre wph
      c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co wph cR rmanstepb.1
      rmanstepb.2 rmanstepb.3 rmrtrp rpge0d wph cR rmanstepb.1 rmanstepb.2
      rmanstepb.3 rmrate rmanstepb.4 rmanstepb.5 rmblhol rmanstepq.4
      rmanstepq.o rmanstepq.3 wph vx cC cR rmanstepb.1 rmanstepb.2 rmanstepb.3
      rmanstepb.4 rmanstepb.5 rmbldvb wph cR rmanstepb.1 rmanstepb.2
      rmanstepb.3 rmrtrp rmblrecdv $.
$}

${
  $d x ph $.
  $d x R $.
  $d x C $.
  rmanstepf.1 $e |- ( ph -> F : A -1-1-> B ) $.
  rmanstepf.2 $e |- ( ph -> A C_ dom ( CC _D F ) ) $.
  rmanstepf.3 $e |- ( ph -> Z e. A ) $.
  rmanstepf.4 $e |- ( ph -> ( F ` Z ) = 0 ) $.
  rmanstepf.5 $e |- ( ph -> ( ( CC _D F ) ` Z ) e. RR+ ) $.
  rmanstepc.1 $e |- ( ph -> Q : B --> ( 0 ( ball ` ( abs o. - ) ) 1 ) ) $.
  rmanstepc.2 $e |- ( ph -> B C_ dom ( CC _D Q ) ) $.
  rmanstepc.3 $e |- ( ph -> ( Q ` 0 ) = 0 ) $.
  rmanstepr.1 $e |- ( ph -> R e. RR ) $.
  rmanstepr.2 $e |- ( ph -> 0 < R ) $.
  rmanstepr.3 $e |- ( ph -> R < 1 ) $.
  rmanstepr.4 $e |- ( ph -> C e. CC ) $.
  rmanstepr.5 $e |- ( ph -> ( abs ` C ) = 1 ) $.
  rmanstep.inv $e |- ( ph -> ( ( x e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> ( x
    x. ( ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) - ( C x. x ) ) / ( 1 - ( ( (
    2 x. ( sqrt ` R ) ) / ( 1 + R ) ) x. ( C x. x ) ) ) ) ) ) o. Q ) = ( _I |`
    B ) ) $.
  $( The forward derivative after one correction is multiplied by the
    reciprocal radial factor. $)
  rmanstepd $p |- ( ph -> ( ( CC _D ( Q o. F ) ) ` Z ) = ( ( ( CC _D F ) ` Z )
    x. ( 1 / ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) ) ) ) $=
    wph cZ cc cQ cF ccom cdv co cfv cc0 cc cQ cdv co cfv cZ cc cF cdv co cfv
      cmul co c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cdiv co cZ cc
      cF cdv co cfv cmul co cZ cc cF cdv co cfv c1 c2 cR csqrt cfv cmul co c1
      cR caddc co cdiv co cdiv co cmul co wph cA cB cc0 c1 cabs cmin ccom cbl
      cfv co cF cQ cZ wph cA cB cF rmanstepf.1 f1fd rmanstepc.1 rmanstepf.2
      rmanstepc.2 rmanstepf.3 rmanstepf.4 rmanchain wph cc0 cc cQ cdv co cfv
      c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cdiv co cZ cc cF cdv
      co cfv cmul wph vx cB cC cQ cR rmanstepr.1 rmanstepr.2 rmanstepr.3
      rmanstepr.4 rmanstepr.5 rmanstepc.1 rmanstepc.2 rmanstepc.3 rmanstep.inv
      wph cZ cF cfv cc0 cB rmanstepf.4 wph cA cB cZ cF wph cA cB cF
      rmanstepf.1 f1fd rmanstepf.3 ffvelcdmd eqeltrrd rmanstepq oveq1d wph c1
      c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cdiv co cZ cc cF cdv co
      cfv wph c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cdiv co wph c2
      cR csqrt cfv cmul co c1 cR caddc co cdiv co crp wcel c1 c2 cR csqrt cfv
      cmul co c1 cR caddc co cdiv co cdiv co crp wcel wph cR rmanstepr.1
      rmanstepr.2 rmanstepr.3 rmrtrp c2 cR csqrt cfv cmul co c1 cR caddc co
      cdiv co rpreccl syl rpcnd wph cZ cc cF cdv co cfv rmanstepf.5 rpcnd
      mulcomd 3eqtrd $.
  $( The new derivative at the base point remains positive real. $)
  rmanstepp $p |- ( ph -> ( ( CC _D ( Q o. F ) ) ` Z ) e. RR+ ) $=
    wph cZ cc cQ cF ccom cdv co cfv cZ cc cF cdv co cfv c1 c2 cR csqrt cfv
      cmul co c1 cR caddc co cdiv co cdiv co cmul co crp wph vx cA cB cC cQ cR
      cF cZ rmanstepf.1 rmanstepf.2 rmanstepf.3 rmanstepf.4 rmanstepf.5
      rmanstepc.1 rmanstepc.2 rmanstepc.3 rmanstepr.1 rmanstepr.2 rmanstepr.3
      rmanstepr.4 rmanstepr.5 rmanstep.inv rmanstepd wph cZ cc cF cdv co cfv
      c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cdiv co rmanstepf.5
      wph c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co crp wcel c1 c2 cR
      csqrt cfv cmul co c1 cR caddc co cdiv co cdiv co crp wcel wph cR
      rmanstepr.1 rmanstepr.2 rmanstepr.3 rmrtrp c2 cR csqrt cfv cmul co c1 cR
      caddc co cdiv co rpreccl syl rpmulcld eqeltrd $.
  $( The derivative of the actual composite at the base point increases
    strictly. $)
  rmansteplt $p |- ( ph -> ( ( CC _D F ) ` Z ) < ( ( CC _D ( Q o. F ) ) ` Z )
    ) $=
    wph cZ cc cF cdv co cfv cZ cc cF cdv co cfv c1 c2 cR csqrt cfv cmul co c1
      cR caddc co cdiv co cdiv co cmul co cZ cc cQ cF ccom cdv co cfv clt wph
      cR cZ cc cF cdv co cfv rmanstepr.1 rmanstepr.2 rmanstepr.3 wph cZ cc cF
      cdv co cfv rmanstepf.5 rpred wph cZ cc cF cdv co cfv rmanstepf.5 rpgt0d
      rmrtgain2 wph vx cA cB cC cQ cR cF cZ rmanstepf.1 rmanstepf.2
      rmanstepf.3 rmanstepf.4 rmanstepf.5 rmanstepc.1 rmanstepc.2 rmanstepc.3
      rmanstepr.1 rmanstepr.2 rmanstepr.3 rmanstepr.4 rmanstepr.5 rmanstep.inv
      rmanstepd breqtrrd $.
  $( One forward update in the omitted-point construction.  Given a
    holomorphic branch fixing zero and right inverse to the indicated Blaschke
    map, the composite is injective, holomorphic and normalized, with strictly
    increased positive derivative. $)
  rmanstep $p |- ( ph -> ( ( ( Q o. F ) : A -1-1-> ( 0 ( ball ` ( abs o. - ) )
    1 ) /\ A C_ dom ( CC _D ( Q o. F ) ) /\ ( ( Q o. F ) ` Z ) = 0 ) /\ ( ( (
    CC _D ( Q o. F ) ) ` Z ) e. RR+ /\ ( ( CC _D F ) ` Z ) < ( ( CC _D ( Q o.
    F ) ) ` Z ) ) ) ) $=
    wph cA cc0 c1 cabs cmin ccom cbl cfv co cQ cF ccom wf1 cA cc cQ cF ccom
      cdv co cdm wss cZ cQ cF ccom cfv cc0 wceq w3a cZ cc cQ cF ccom cdv co
      cfv crp wcel cZ cc cF cdv co cfv cZ cc cQ cF ccom cdv co cfv clt wbr wa
      wph cA cc0 c1 cabs cmin ccom cbl cfv co cQ cF ccom wf1 cA cc cQ cF ccom
      cdv co cdm wss cZ cQ cF ccom cfv cc0 wceq wph cB cc0 c1 cabs cmin ccom
      cbl cfv co cQ wf1 cA cB cF wf1 cA cc0 c1 cabs cmin ccom cbl cfv co cQ cF
      ccom wf1 wph cB cc0 c1 cabs cmin ccom cbl cfv co cQ wf vx cc0 c1 cabs
      cmin ccom cbl cfv co vx cv c2 cR csqrt cfv cmul co c1 cR caddc co cdiv
      co cC vx cv cmul co cmin co c1 c2 cR csqrt cfv cmul co c1 cR caddc co
      cdiv co cC vx cv cmul co cmul co cmin co cdiv co cmul co cmpt cQ ccom
      cid cB cres wceq cB cc0 c1 cabs cmin ccom cbl cfv co cQ wf1 rmanstepc.1
      rmanstep.inv cB cc0 c1 cabs cmin ccom cbl cfv co vx cc0 c1 cabs cmin
      ccom cbl cfv co vx cv c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC
      vx cv cmul co cmin co c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co
      cC vx cv cmul co cmul co cmin co cdiv co cmul co cmpt cQ fcof1 syl2anc
      rmanstepf.1 cA cB cc0 c1 cabs cmin ccom cbl cfv co cQ cF f1co syl2anc
      wph cA cB cc0 c1 cabs cmin ccom cbl cfv co cF cQ wph cA cB cF
      rmanstepf.1 f1fd rmanstepc.1 rmanstepf.2 rmanstepc.2 rmancomp wph cA cB
      cF cQ cZ wph cA cB cF rmanstepf.1 f1fd rmanstepf.3 rmanstepf.4
      rmanstepc.3 rmanzero 3jca wph cZ cc cQ cF ccom cdv co cfv crp wcel cZ cc
      cF cdv co cfv cZ cc cQ cF ccom cdv co cfv clt wbr wph vx cA cB cC cQ cR
      cF cZ rmanstepf.1 rmanstepf.2 rmanstepf.3 rmanstepf.4 rmanstepf.5
      rmanstepc.1 rmanstepc.2 rmanstepc.3 rmanstepr.1 rmanstepr.2 rmanstepr.3
      rmanstepr.4 rmanstepr.5 rmanstep.inv rmanstepp wph vx cA cB cC cQ cR cF
      cZ rmanstepf.1 rmanstepf.2 rmanstepf.3 rmanstepf.4 rmanstepf.5
      rmanstepc.1 rmanstepc.2 rmanstepc.3 rmanstepr.1 rmanstepr.2 rmanstepr.3
      rmanstepr.4 rmanstepr.5 rmanstep.inv rmansteplt jca jca $.
$}

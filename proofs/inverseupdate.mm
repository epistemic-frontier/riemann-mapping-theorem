${
  $d x ph $.
  $d x R $.
  $d x C $.
  rmanstepg.1 $e |- ( ph -> G : ( 0 ( ball ` ( abs o. - ) ) 1 ) --> ( 0 ( ball
    ` ( abs o. - ) ) 1 ) ) $.
  rmanstepg.2 $e |- ( ph -> ( 0 ( ball ` ( abs o. - ) ) 1 ) C_ dom ( CC _D G )
    ) $.
  rmanstepgb.1 $e |- ( ph -> R e. RR ) $.
  rmanstepgb.2 $e |- ( ph -> 0 < R ) $.
  rmanstepgb.3 $e |- ( ph -> R < 1 ) $.
  rmanstepgb.4 $e |- ( ph -> C e. CC ) $.
  rmanstepgb.5 $e |- ( ph -> ( abs ` C ) = 1 ) $.
  $( The inverse derivative after one explicit Blaschke update is the previous
    derivative times the radial factor. $)
  rmanstepgd $p |- ( ph -> ( ( CC _D ( G o. ( x e. ( 0 ( ball ` ( abs o. - ) )
    1 ) |-> ( x x. ( ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) - ( C x. x ) ) /
    ( 1 - ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) x. ( C x. x ) ) ) ) ) ) ) )
    ` 0 ) = ( ( ( CC _D G ) ` 0 ) x. ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) ) )
    $=
    wph cc0 cc cG vx cc0 c1 cabs cmin ccom cbl cfv co vx cv c2 cR csqrt cfv
      cmul co c1 cR caddc co cdiv co cC vx cv cmul co cmin co c1 c2 cR csqrt
      cfv cmul co c1 cR caddc co cdiv co cC vx cv cmul co cmul co cmin co cdiv
      co cmul co cmpt ccom cdv co cfv cc0 cc cG cdv co cfv cc0 cc vx cc0 c1
      cabs cmin ccom cbl cfv co vx cv c2 cR csqrt cfv cmul co c1 cR caddc co
      cdiv co cC vx cv cmul co cmin co c1 c2 cR csqrt cfv cmul co c1 cR caddc
      co cdiv co cC vx cv cmul co cmul co cmin co cdiv co cmul co cmpt cdv co
      cfv cmul co cc0 cc cG cdv co cfv c2 cR csqrt cfv cmul co c1 cR caddc co
      cdiv co cmul co wph cc0 c1 cabs cmin ccom cbl cfv co cc0 c1 cabs cmin
      ccom cbl cfv co cc0 c1 cabs cmin ccom cbl cfv co vx cc0 c1 cabs cmin
      ccom cbl cfv co vx cv c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC
      vx cv cmul co cmin co c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co
      cC vx cv cmul co cmul co cmin co cdiv co cmul co cmpt cG cc0 wph vx cC
      c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co wph cR rmanstepgb.1
      rmanstepgb.2 rmanstepgb.3 rmrtre wph c2 cR csqrt cfv cmul co c1 cR caddc
      co cdiv co wph cR rmanstepgb.1 rmanstepgb.2 rmanstepgb.3 rmrtrp rpge0d
      wph cR rmanstepgb.1 rmanstepgb.2 rmanstepgb.3 rmrate rmanstepgb.4
      rmanstepgb.5 rmblf rmanstepg.1 wph vx cC c2 cR csqrt cfv cmul co c1 cR
      caddc co cdiv co wph cR rmanstepgb.1 rmanstepgb.2 rmanstepgb.3 rmrtre
      wph c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co wph cR rmanstepgb.1
      rmanstepgb.2 rmanstepgb.3 rmrtrp rpge0d wph cR rmanstepgb.1 rmanstepgb.2
      rmanstepgb.3 rmrate rmanstepgb.4 rmanstepgb.5 rmblhol rmanstepg.2 cc0
      cc0 c1 cabs cmin ccom cbl cfv co wcel wph rmdkb0 a1i wph vx cC c2 cR
      csqrt cfv cmul co c1 cR caddc co cdiv co wph cR rmanstepgb.1
      rmanstepgb.2 rmanstepgb.3 rmrtre wph c2 cR csqrt cfv cmul co c1 cR caddc
      co cdiv co wph cR rmanstepgb.1 rmanstepgb.2 rmanstepgb.3 rmrtrp rpge0d
      wph cR rmanstepgb.1 rmanstepgb.2 rmanstepgb.3 rmrate rmanstepgb.4
      rmanstepgb.5 rmblfv0 rmanchain wph cc0 cc vx cc0 c1 cabs cmin ccom cbl
      cfv co vx cv c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC vx cv
      cmul co cmin co c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC vx
      cv cmul co cmul co cmin co cdiv co cmul co cmpt cdv co cfv c2 cR csqrt
      cfv cmul co c1 cR caddc co cdiv co cc0 cc cG cdv co cfv cmul wph vx cC
      cR rmanstepgb.1 rmanstepgb.2 rmanstepgb.3 rmanstepgb.4 rmanstepgb.5
      rmbldvb oveq2d eqtrd $.
  rmanstepg.z $e |- ( ph -> ( G ` 0 ) = 0 ) $.
  $( Precomposition with the explicit Blaschke correction preserves
    holomorphic disk self-maps fixing zero. $)
  rmanstepg $p |- ( ph -> ( ( G o. ( x e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |->
    ( x x. ( ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) - ( C x. x ) ) / ( 1 - (
    ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) x. ( C x. x ) ) ) ) ) ) ) : ( 0 (
    ball ` ( abs o. - ) ) 1 ) --> ( 0 ( ball ` ( abs o. - ) ) 1 ) /\ ( 0 (
    ball ` ( abs o. - ) ) 1 ) C_ dom ( CC _D ( G o. ( x e. ( 0 ( ball ` ( abs
    o. - ) ) 1 ) |-> ( x x. ( ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) - ( C x.
    x ) ) / ( 1 - ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) x. ( C x. x ) ) ) )
    ) ) ) ) /\ ( ( G o. ( x e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> ( x x. ( (
    ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) - ( C x. x ) ) / ( 1 - ( ( ( 2 x. (
    sqrt ` R ) ) / ( 1 + R ) ) x. ( C x. x ) ) ) ) ) ) ) ` 0 ) = 0 ) ) $=
    wph cc0 c1 cabs cmin ccom cbl cfv co cc0 c1 cabs cmin ccom cbl cfv co cG
      vx cc0 c1 cabs cmin ccom cbl cfv co vx cv c2 cR csqrt cfv cmul co c1 cR
      caddc co cdiv co cC vx cv cmul co cmin co c1 c2 cR csqrt cfv cmul co c1
      cR caddc co cdiv co cC vx cv cmul co cmul co cmin co cdiv co cmul co
      cmpt ccom wf cc0 c1 cabs cmin ccom cbl cfv co cc cG vx cc0 c1 cabs cmin
      ccom cbl cfv co vx cv c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC
      vx cv cmul co cmin co c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co
      cC vx cv cmul co cmul co cmin co cdiv co cmul co cmpt ccom cdv co cdm
      wss cc0 cG vx cc0 c1 cabs cmin ccom cbl cfv co vx cv c2 cR csqrt cfv
      cmul co c1 cR caddc co cdiv co cC vx cv cmul co cmin co c1 c2 cR csqrt
      cfv cmul co c1 cR caddc co cdiv co cC vx cv cmul co cmul co cmin co cdiv
      co cmul co cmpt ccom cfv cc0 wceq wph cc0 c1 cabs cmin ccom cbl cfv co
      cc0 c1 cabs cmin ccom cbl cfv co cG wf cc0 c1 cabs cmin ccom cbl cfv co
      cc0 c1 cabs cmin ccom cbl cfv co vx cc0 c1 cabs cmin ccom cbl cfv co vx
      cv c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC vx cv cmul co cmin
      co c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC vx cv cmul co
      cmul co cmin co cdiv co cmul co cmpt wf cc0 c1 cabs cmin ccom cbl cfv co
      cc0 c1 cabs cmin ccom cbl cfv co cG vx cc0 c1 cabs cmin ccom cbl cfv co
      vx cv c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC vx cv cmul co
      cmin co c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC vx cv cmul
      co cmul co cmin co cdiv co cmul co cmpt ccom wf rmanstepg.1 wph vx cC c2
      cR csqrt cfv cmul co c1 cR caddc co cdiv co wph cR rmanstepgb.1
      rmanstepgb.2 rmanstepgb.3 rmrtre wph c2 cR csqrt cfv cmul co c1 cR caddc
      co cdiv co wph cR rmanstepgb.1 rmanstepgb.2 rmanstepgb.3 rmrtrp rpge0d
      wph cR rmanstepgb.1 rmanstepgb.2 rmanstepgb.3 rmrate rmanstepgb.4
      rmanstepgb.5 rmblf cc0 c1 cabs cmin ccom cbl cfv co cc0 c1 cabs cmin
      ccom cbl cfv co cc0 c1 cabs cmin ccom cbl cfv co cG vx cc0 c1 cabs cmin
      ccom cbl cfv co vx cv c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC
      vx cv cmul co cmin co c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co
      cC vx cv cmul co cmul co cmin co cdiv co cmul co cmpt fco syl2anc wph
      cc0 c1 cabs cmin ccom cbl cfv co cc0 c1 cabs cmin ccom cbl cfv co cc0 c1
      cabs cmin ccom cbl cfv co vx cc0 c1 cabs cmin ccom cbl cfv co vx cv c2
      cR csqrt cfv cmul co c1 cR caddc co cdiv co cC vx cv cmul co cmin co c1
      c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC vx cv cmul co cmul co
      cmin co cdiv co cmul co cmpt cG wph vx cC c2 cR csqrt cfv cmul co c1 cR
      caddc co cdiv co wph cR rmanstepgb.1 rmanstepgb.2 rmanstepgb.3 rmrtre
      wph c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co wph cR rmanstepgb.1
      rmanstepgb.2 rmanstepgb.3 rmrtrp rpge0d wph cR rmanstepgb.1 rmanstepgb.2
      rmanstepgb.3 rmrate rmanstepgb.4 rmanstepgb.5 rmblf rmanstepg.1 wph vx
      cC c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co wph cR rmanstepgb.1
      rmanstepgb.2 rmanstepgb.3 rmrtre wph c2 cR csqrt cfv cmul co c1 cR caddc
      co cdiv co wph cR rmanstepgb.1 rmanstepgb.2 rmanstepgb.3 rmrtrp rpge0d
      wph cR rmanstepgb.1 rmanstepgb.2 rmanstepgb.3 rmrate rmanstepgb.4
      rmanstepgb.5 rmblhol rmanstepg.2 rmancomp wph cc0 c1 cabs cmin ccom cbl
      cfv co cc0 c1 cabs cmin ccom cbl cfv co vx cc0 c1 cabs cmin ccom cbl cfv
      co vx cv c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC vx cv cmul co
      cmin co c1 c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co cC vx cv cmul
      co cmul co cmin co cdiv co cmul co cmpt cG cc0 wph vx cC c2 cR csqrt cfv
      cmul co c1 cR caddc co cdiv co wph cR rmanstepgb.1 rmanstepgb.2
      rmanstepgb.3 rmrtre wph c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co
      wph cR rmanstepgb.1 rmanstepgb.2 rmanstepgb.3 rmrtrp rpge0d wph cR
      rmanstepgb.1 rmanstepgb.2 rmanstepgb.3 rmrate rmanstepgb.4 rmanstepgb.5
      rmblf cc0 cc0 c1 cabs cmin ccom cbl cfv co wcel wph rmdkb0 a1i wph vx cC
      c2 cR csqrt cfv cmul co c1 cR caddc co cdiv co wph cR rmanstepgb.1
      rmanstepgb.2 rmanstepgb.3 rmrtre wph c2 cR csqrt cfv cmul co c1 cR caddc
      co cdiv co wph cR rmanstepgb.1 rmanstepgb.2 rmanstepgb.3 rmrtrp rpge0d
      wph cR rmanstepgb.1 rmanstepgb.2 rmanstepgb.3 rmrate rmanstepgb.4
      rmanstepgb.5 rmblfv0 rmanstepg.z rmanzero 3jca $.
  rmanstepg.p $e |- ( ph -> ( ( CC _D G ) ` 0 ) e. RR+ ) $.
  $( The updated inverse retains a positive real derivative. $)
  rmanstepgp $p |- ( ph -> ( ( CC _D ( G o. ( x e. ( 0 ( ball ` ( abs o. - ) )
    1 ) |-> ( x x. ( ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) - ( C x. x ) ) /
    ( 1 - ( ( ( 2 x. ( sqrt ` R ) ) / ( 1 + R ) ) x. ( C x. x ) ) ) ) ) ) ) )
    ` 0 ) e. RR+ ) $=
    wph cc0 cc cG vx cc0 c1 cabs cmin ccom cbl cfv co vx cv c2 cR csqrt cfv
      cmul co c1 cR caddc co cdiv co cC vx cv cmul co cmin co c1 c2 cR csqrt
      cfv cmul co c1 cR caddc co cdiv co cC vx cv cmul co cmul co cmin co cdiv
      co cmul co cmpt ccom cdv co cfv cc0 cc cG cdv co cfv c2 cR csqrt cfv
      cmul co c1 cR caddc co cdiv co cmul co crp wph vx cC cR cG rmanstepg.1
      rmanstepg.2 rmanstepgb.1 rmanstepgb.2 rmanstepgb.3 rmanstepgb.4
      rmanstepgb.5 rmanstepgd wph cc0 cc cG cdv co cfv c2 cR csqrt cfv cmul co
      c1 cR caddc co cdiv co rmanstepg.p wph cR rmanstepgb.1 rmanstepgb.2
      rmanstepgb.3 rmrtrp rpmulcld eqeltrd $.
$}

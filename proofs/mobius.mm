${
  rmanmc.1 $e |- ( ph -> T e. ( 0 ( ball ` ( abs o. - ) ) 1 ) ) $.
  rmanmc.2 $e |- ( ph -> Z e. ( 0 ( ball ` ( abs o. - ) ) 1 ) ) $.
  $( The complex-parameter Mobius involution preserves the unit disk. $)
  rmanmccl $p |- ( ph -> ( ( T - Z ) / ( 1 - ( ( * ` T ) x. Z ) ) ) e. ( 0 (
    ball ` ( abs o. - ) ) 1 ) ) $=
    wph cT cZ cmin co c1 cT ccj cfv cZ cmul co cmin co cdiv co cc wcel cT cZ
      cmin co c1 cT ccj cfv cZ cmul co cmin co cdiv co cabs cfv c1 clt wbr wa
      cT cZ cmin co c1 cT ccj cfv cZ cmul co cmin co cdiv co cc0 c1 cabs cmin
      ccom cbl cfv co wcel wph cT cZ cmin co c1 cT ccj cfv cZ cmul co cmin co
      cdiv co cc wcel cT cZ cmin co c1 cT ccj cfv cZ cmul co cmin co cdiv co
      cabs cfv c1 clt wbr wph cT ccj cfv cT cZ wph cT cc wcel cT cabs cfv c1
      clt wbr wph cT cc0 c1 cabs cmin ccom cbl cfv co wcel cT cc wcel cT cabs
      cfv c1 clt wbr wa rmanmc.1 cT rmdkbel sylib simpld wph cT wph cT cc wcel
      cT cabs cfv c1 clt wbr wph cT cc0 c1 cabs cmin ccom cbl cfv co wcel cT
      cc wcel cT cabs cfv c1 clt wbr wa rmanmc.1 cT rmdkbel sylib simpld cjcld
      wph cT ccj cfv eqidd wph cZ cc wcel cZ cabs cfv c1 clt wbr wph cZ cc0 c1
      cabs cmin ccom cbl cfv co wcel cZ cc wcel cZ cabs cfv c1 clt wbr wa
      rmanmc.2 cZ rmdkbel sylib simpld wph cT cc wcel cT cabs cfv c1 clt wbr
      wph cT cc0 c1 cabs cmin ccom cbl cfv co wcel cT cc wcel cT cabs cfv c1
      clt wbr wa rmanmc.1 cT rmdkbel sylib simprd wph cZ cc wcel cZ cabs cfv
      c1 clt wbr wph cZ cc0 c1 cabs cmin ccom cbl cfv co wcel cZ cc wcel cZ
      cabs cfv c1 clt wbr wa rmanmc.2 cZ rmdkbel sylib simprd rmmbccl wph cT
      ccj cfv cT cZ wph cT cc wcel cT cabs cfv c1 clt wbr wph cT cc0 c1 cabs
      cmin ccom cbl cfv co wcel cT cc wcel cT cabs cfv c1 clt wbr wa rmanmc.1
      cT rmdkbel sylib simpld wph cT wph cT cc wcel cT cabs cfv c1 clt wbr wph
      cT cc0 c1 cabs cmin ccom cbl cfv co wcel cT cc wcel cT cabs cfv c1 clt
      wbr wa rmanmc.1 cT rmdkbel sylib simpld cjcld wph cT ccj cfv eqidd wph
      cZ cc wcel cZ cabs cfv c1 clt wbr wph cZ cc0 c1 cabs cmin ccom cbl cfv
      co wcel cZ cc wcel cZ cabs cfv c1 clt wbr wa rmanmc.2 cZ rmdkbel sylib
      simpld wph cT cc wcel cT cabs cfv c1 clt wbr wph cT cc0 c1 cabs cmin
      ccom cbl cfv co wcel cT cc wcel cT cabs cfv c1 clt wbr wa rmanmc.1 cT
      rmdkbel sylib simprd wph cZ cc wcel cZ cabs cfv c1 clt wbr wph cZ cc0 c1
      cabs cmin ccom cbl cfv co wcel cZ cc wcel cZ cabs cfv c1 clt wbr wa
      rmanmc.2 cZ rmdkbel sylib simprd rmmbclt jca cT cZ cmin co c1 cT ccj cfv
      cZ cmul co cmin co cdiv co rmdkbel sylibr $.
  $( The denominator is nonzero throughout the disk. $)
  rmanmcd $p |- ( ph -> ( 1 - ( ( * ` T ) x. Z ) ) =/= 0 ) $=
    wph cT ccj cfv cT cZ wph cT cc wcel cT cabs cfv c1 clt wbr wph cT cc0 c1
      cabs cmin ccom cbl cfv co wcel cT cc wcel cT cabs cfv c1 clt wbr wa
      rmanmc.1 cT rmdkbel sylib simpld wph cT wph cT cc wcel cT cabs cfv c1
      clt wbr wph cT cc0 c1 cabs cmin ccom cbl cfv co wcel cT cc wcel cT cabs
      cfv c1 clt wbr wa rmanmc.1 cT rmdkbel sylib simpld cjcld wph cT ccj cfv
      eqidd wph cZ cc wcel cZ cabs cfv c1 clt wbr wph cZ cc0 c1 cabs cmin ccom
      cbl cfv co wcel cZ cc wcel cZ cabs cfv c1 clt wbr wa rmanmc.2 cZ rmdkbel
      sylib simpld wph cT cc wcel cT cabs cfv c1 clt wbr wph cT cc0 c1 cabs
      cmin ccom cbl cfv co wcel cT cc wcel cT cabs cfv c1 clt wbr wa rmanmc.1
      cT rmdkbel sylib simprd wph cZ cc wcel cZ cabs cfv c1 clt wbr wph cZ cc0
      c1 cabs cmin ccom cbl cfv co wcel cZ cc wcel cZ cabs cfv c1 clt wbr wa
      rmanmc.2 cZ rmdkbel sylib simprd rmmbcden $.
  $( Applying the same disk transformation twice recovers the input. $)
  rmanmci $p |- ( ph -> ( ( T - ( ( T - Z ) / ( 1 - ( ( * ` T ) x. Z ) ) ) ) /
    ( 1 - ( ( * ` T ) x. ( ( T - Z ) / ( 1 - ( ( * ` T ) x. Z ) ) ) ) ) ) = Z
    ) $=
    wph cT ccj cfv cT cZ wph cT cc wcel cT cabs cfv c1 clt wbr wph cT cc0 c1
      cabs cmin ccom cbl cfv co wcel cT cc wcel cT cabs cfv c1 clt wbr wa
      rmanmc.1 cT rmdkbel sylib simpld wph cT wph cT cc wcel cT cabs cfv c1
      clt wbr wph cT cc0 c1 cabs cmin ccom cbl cfv co wcel cT cc wcel cT cabs
      cfv c1 clt wbr wa rmanmc.1 cT rmdkbel sylib simpld cjcld wph cT ccj cfv
      eqidd wph cZ cc wcel cZ cabs cfv c1 clt wbr wph cZ cc0 c1 cabs cmin ccom
      cbl cfv co wcel cZ cc wcel cZ cabs cfv c1 clt wbr wa rmanmc.2 cZ rmdkbel
      sylib simpld wph cT cc wcel cT cabs cfv c1 clt wbr wph cT cc0 c1 cabs
      cmin ccom cbl cfv co wcel cT cc wcel cT cabs cfv c1 clt wbr wa rmanmc.1
      cT rmdkbel sylib simprd wph cZ cc wcel cZ cabs cfv c1 clt wbr wph cZ cc0
      c1 cabs cmin ccom cbl cfv co wcel cZ cc wcel cZ cabs cfv c1 clt wbr wa
      rmanmc.2 cZ rmdkbel sylib simprd rmmbcinv $.
$}

${
  $d x T $.
  $d x ph $.
  $d x Z $.
  rmanmcfv.1 $e |- ( ph -> T e. ( 0 ( ball ` ( abs o. - ) ) 1 ) ) $.
  rmanmcfv.2 $e |- ( ph -> Z e. ( 0 ( ball ` ( abs o. - ) ) 1 ) ) $.
  $( Evaluation of the disk involution. $)
  rmanmcfv $p |- ( ph -> ( ( x e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> ( ( T -
    x ) / ( 1 - ( ( * ` T ) x. x ) ) ) ) ` Z ) = ( ( T - Z ) / ( 1 - ( ( * ` T
    ) x. Z ) ) ) ) $=
    wph vx cZ cT vx cv cmin co c1 cT ccj cfv vx cv cmul co cmin co cdiv co cT
      cZ cmin co c1 cT ccj cfv cZ cmul co cmin co cdiv co cc0 c1 cabs cmin
      ccom cbl cfv co vx cc0 c1 cabs cmin ccom cbl cfv co cT vx cv cmin co c1
      cT ccj cfv vx cv cmul co cmin co cdiv co cmpt cc vx cc0 c1 cabs cmin
      ccom cbl cfv co cT vx cv cmin co c1 cT ccj cfv vx cv cmul co cmin co
      cdiv co cmpt eqid vx cv cZ wceq cT vx cv cmin co cT cZ cmin co c1 cT ccj
      cfv vx cv cmul co cmin co c1 cT ccj cfv cZ cmul co cmin co cdiv vx cv cZ
      cT cmin oveq2 vx cv cZ wceq cT ccj cfv vx cv cmul co cT ccj cfv cZ cmul
      co c1 cmin vx cv cZ cT ccj cfv cmul oveq2 oveq2d oveq12d rmanmcfv.2 wph
      cT cZ cmin co c1 cT ccj cfv cZ cmul co cmin co cdiv co cc wcel cT cZ
      cmin co c1 cT ccj cfv cZ cmul co cmin co cdiv co cabs cfv c1 clt wbr wph
      cT cZ cmin co c1 cT ccj cfv cZ cmul co cmin co cdiv co cc0 c1 cabs cmin
      ccom cbl cfv co wcel cT cZ cmin co c1 cT ccj cfv cZ cmul co cmin co cdiv
      co cc wcel cT cZ cmin co c1 cT ccj cfv cZ cmul co cmin co cdiv co cabs
      cfv c1 clt wbr wa wph cT cZ rmanmcfv.1 rmanmcfv.2 rmanmccl cT cZ cmin co
      c1 cT ccj cfv cZ cmul co cmin co cdiv co rmdkbel sylib simpld fvmptd3 $.
$}

${
  $d x T $.
  $d x ph $.
  $d x y $.
  $d y T $.
  $d y ph $.
  rmanmob.t $e |- ( ph -> T e. ( 0 ( ball ` ( abs o. - ) ) 1 ) ) $.
  $( The complex-parameter transformation as a function on the entire disk. $)
  rmanmobf $p |- ( ph -> ( x e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> ( ( T - x
    ) / ( 1 - ( ( * ` T ) x. x ) ) ) ) : ( 0 ( ball ` ( abs o. - ) ) 1 ) --> (
    0 ( ball ` ( abs o. - ) ) 1 ) ) $=
    wph vx cc0 c1 cabs cmin ccom cbl cfv co cT vx cv cmin co c1 cT ccj cfv vx
      cv cmul co cmin co cdiv co cc0 c1 cabs cmin ccom cbl cfv co wph vx cv
      cc0 c1 cabs cmin ccom cbl cfv co wcel wa cT vx cv wph cT cc0 c1 cabs
      cmin ccom cbl cfv co wcel vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel
      rmanmob.t adantr wph vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel simpr
      rmanmccl fmpttd $.
  $( The transformation sends the chosen disk point to zero. $)
  rmanmob0 $p |- ( ph -> ( ( x e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> ( ( T -
    x ) / ( 1 - ( ( * ` T ) x. x ) ) ) ) ` T ) = 0 ) $=
    wph cT vx cc0 c1 cabs cmin ccom cbl cfv co cT vx cv cmin co c1 cT ccj cfv
      vx cv cmul co cmin co cdiv co cmpt cfv cT cT cmin co c1 cT ccj cfv cT
      cmul co cmin co cdiv co cc0 wph vx cT cT rmanmob.t rmanmob.t rmanmcfv
      wph cT ccj cfv cT wph cT cc wcel cT cabs cfv c1 clt wbr wph cT cc0 c1
      cabs cmin ccom cbl cfv co wcel cT cc wcel cT cabs cfv c1 clt wbr wa
      rmanmob.t cT rmdkbel sylib simpld wph cT wph cT cc wcel cT cabs cfv c1
      clt wbr wph cT cc0 c1 cabs cmin ccom cbl cfv co wcel cT cc wcel cT cabs
      cfv c1 clt wbr wa rmanmob.t cT rmdkbel sylib simpld cjcld wph cT ccj cfv
      eqidd wph cT cc wcel cT cabs cfv c1 clt wbr wph cT cc0 c1 cabs cmin ccom
      cbl cfv co wcel cT cc wcel cT cabs cfv c1 clt wbr wa rmanmob.t cT
      rmdkbel sylib simprd rmmbct eqtrd $.
  $( The square of the complex-parameter disk map under composition is the
    restricted identity. $)
  rmanmobid $p |- ( ph -> ( ( x e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> ( ( T -
    x ) / ( 1 - ( ( * ` T ) x. x ) ) ) ) o. ( x e. ( 0 ( ball ` ( abs o. - ) )
    1 ) |-> ( ( T - x ) / ( 1 - ( ( * ` T ) x. x ) ) ) ) ) = ( _I |` ( 0 (
    ball ` ( abs o. - ) ) 1 ) ) ) $=
    wph vx cc0 c1 cabs cmin ccom cbl cfv co cT vx cv cmin co c1 cT ccj cfv vx
      cv cmul co cmin co cdiv co cmpt vx cc0 c1 cabs cmin ccom cbl cfv co cT
      vx cv cmin co c1 cT ccj cfv vx cv cmul co cmin co cdiv co cmpt ccom vy
      cc0 c1 cabs cmin ccom cbl cfv co vy cv cmpt cid cc0 c1 cabs cmin ccom
      cbl cfv co cres wph vx cc0 c1 cabs cmin ccom cbl cfv co cT vx cv cmin co
      c1 cT ccj cfv vx cv cmul co cmin co cdiv co cmpt vx cc0 c1 cabs cmin
      ccom cbl cfv co cT vx cv cmin co c1 cT ccj cfv vx cv cmul co cmin co
      cdiv co cmpt ccom vy cc0 c1 cabs cmin ccom cbl cfv co vy cv vx cc0 c1
      cabs cmin ccom cbl cfv co cT vx cv cmin co c1 cT ccj cfv vx cv cmul co
      cmin co cdiv co cmpt cfv vx cc0 c1 cabs cmin ccom cbl cfv co cT vx cv
      cmin co c1 cT ccj cfv vx cv cmul co cmin co cdiv co cmpt cfv cmpt vy cc0
      c1 cabs cmin ccom cbl cfv co vy cv cmpt wph vy cc0 c1 cabs cmin ccom cbl
      cfv co cc0 c1 cabs cmin ccom cbl cfv co cc0 c1 cabs cmin ccom cbl cfv co
      cc0 c1 cabs cmin ccom cbl cfv co vx cc0 c1 cabs cmin ccom cbl cfv co cT
      vx cv cmin co c1 cT ccj cfv vx cv cmul co cmin co cdiv co cmpt vx cc0 c1
      cabs cmin ccom cbl cfv co cT vx cv cmin co c1 cT ccj cfv vx cv cmul co
      cmin co cdiv co cmpt wph vx cT rmanmob.t rmanmobf cc0 c1 cabs cmin ccom
      cbl cfv co cc0 c1 cabs cmin ccom cbl cfv co wss wph cc0 c1 cabs cmin
      ccom cbl cfv co ssid a1i wph vx cT rmanmob.t rmanmobf fcomptss wph vy
      cc0 c1 cabs cmin ccom cbl cfv co vy cv vx cc0 c1 cabs cmin ccom cbl cfv
      co cT vx cv cmin co c1 cT ccj cfv vx cv cmul co cmin co cdiv co cmpt cfv
      vx cc0 c1 cabs cmin ccom cbl cfv co cT vx cv cmin co c1 cT ccj cfv vx cv
      cmul co cmin co cdiv co cmpt cfv vy cv wph vy cv cc0 c1 cabs cmin ccom
      cbl cfv co wcel wa vy cv vx cc0 c1 cabs cmin ccom cbl cfv co cT vx cv
      cmin co c1 cT ccj cfv vx cv cmul co cmin co cdiv co cmpt cfv vx cc0 c1
      cabs cmin ccom cbl cfv co cT vx cv cmin co c1 cT ccj cfv vx cv cmul co
      cmin co cdiv co cmpt cfv cT vy cv cmin co c1 cT ccj cfv vy cv cmul co
      cmin co cdiv co vx cc0 c1 cabs cmin ccom cbl cfv co cT vx cv cmin co c1
      cT ccj cfv vx cv cmul co cmin co cdiv co cmpt cfv cT cT vy cv cmin co c1
      cT ccj cfv vy cv cmul co cmin co cdiv co cmin co c1 cT ccj cfv cT vy cv
      cmin co c1 cT ccj cfv vy cv cmul co cmin co cdiv co cmul co cmin co cdiv
      co vy cv wph vy cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa vy cv vx cc0
      c1 cabs cmin ccom cbl cfv co cT vx cv cmin co c1 cT ccj cfv vx cv cmul
      co cmin co cdiv co cmpt cfv cT vy cv cmin co c1 cT ccj cfv vy cv cmul co
      cmin co cdiv co vx cc0 c1 cabs cmin ccom cbl cfv co cT vx cv cmin co c1
      cT ccj cfv vx cv cmul co cmin co cdiv co cmpt wph vy cv cc0 c1 cabs cmin
      ccom cbl cfv co wcel wa vx cT vy cv wph cT cc0 c1 cabs cmin ccom cbl cfv
      co wcel vy cv cc0 c1 cabs cmin ccom cbl cfv co wcel rmanmob.t adantr wph
      vy cv cc0 c1 cabs cmin ccom cbl cfv co wcel simpr rmanmcfv fveq2d wph vy
      cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa vx cT cT vy cv cmin co c1 cT
      ccj cfv vy cv cmul co cmin co cdiv co wph cT cc0 c1 cabs cmin ccom cbl
      cfv co wcel vy cv cc0 c1 cabs cmin ccom cbl cfv co wcel rmanmob.t adantr
      wph vy cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa cT vy cv wph cT cc0
      c1 cabs cmin ccom cbl cfv co wcel vy cv cc0 c1 cabs cmin ccom cbl cfv co
      wcel rmanmob.t adantr wph vy cv cc0 c1 cabs cmin ccom cbl cfv co wcel
      simpr rmanmccl rmanmcfv wph vy cv cc0 c1 cabs cmin ccom cbl cfv co wcel
      wa cT vy cv wph cT cc0 c1 cabs cmin ccom cbl cfv co wcel vy cv cc0 c1
      cabs cmin ccom cbl cfv co wcel rmanmob.t adantr wph vy cv cc0 c1 cabs
      cmin ccom cbl cfv co wcel simpr rmanmci 3eqtrd mpteq2dva eqtrd vy cc0 c1
      cabs cmin ccom cbl cfv co mptresid eqtr4di $.
  $( The transformation is a bijection of the unit disk. $)
  rmanmobi $p |- ( ph -> ( x e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> ( ( T - x
    ) / ( 1 - ( ( * ` T ) x. x ) ) ) ) : ( 0 ( ball ` ( abs o. - ) ) 1 )
    -1-1-onto-> ( 0 ( ball ` ( abs o. - ) ) 1 ) ) $=
    wph cc0 c1 cabs cmin ccom cbl cfv co cc0 c1 cabs cmin ccom cbl cfv co vx
      cc0 c1 cabs cmin ccom cbl cfv co cT vx cv cmin co c1 cT ccj cfv vx cv
      cmul co cmin co cdiv co cmpt wf1o vx cc0 c1 cabs cmin ccom cbl cfv co cT
      vx cv cmin co c1 cT ccj cfv vx cv cmul co cmin co cdiv co cmpt ccnv vx
      cc0 c1 cabs cmin ccom cbl cfv co cT vx cv cmin co c1 cT ccj cfv vx cv
      cmul co cmin co cdiv co cmpt wceq wph cc0 c1 cabs cmin ccom cbl cfv co
      cc0 c1 cabs cmin ccom cbl cfv co vx cc0 c1 cabs cmin ccom cbl cfv co cT
      vx cv cmin co c1 cT ccj cfv vx cv cmul co cmin co cdiv co cmpt wf cc0 c1
      cabs cmin ccom cbl cfv co cc0 c1 cabs cmin ccom cbl cfv co vx cc0 c1
      cabs cmin ccom cbl cfv co cT vx cv cmin co c1 cT ccj cfv vx cv cmul co
      cmin co cdiv co cmpt wf wa vx cc0 c1 cabs cmin ccom cbl cfv co cT vx cv
      cmin co c1 cT ccj cfv vx cv cmul co cmin co cdiv co cmpt vx cc0 c1 cabs
      cmin ccom cbl cfv co cT vx cv cmin co c1 cT ccj cfv vx cv cmul co cmin
      co cdiv co cmpt ccom cid cc0 c1 cabs cmin ccom cbl cfv co cres wceq vx
      cc0 c1 cabs cmin ccom cbl cfv co cT vx cv cmin co c1 cT ccj cfv vx cv
      cmul co cmin co cdiv co cmpt vx cc0 c1 cabs cmin ccom cbl cfv co cT vx
      cv cmin co c1 cT ccj cfv vx cv cmul co cmin co cdiv co cmpt ccom cid cc0
      c1 cabs cmin ccom cbl cfv co cres wceq wa cc0 c1 cabs cmin ccom cbl cfv
      co cc0 c1 cabs cmin ccom cbl cfv co vx cc0 c1 cabs cmin ccom cbl cfv co
      cT vx cv cmin co c1 cT ccj cfv vx cv cmul co cmin co cdiv co cmpt wf1o
      vx cc0 c1 cabs cmin ccom cbl cfv co cT vx cv cmin co c1 cT ccj cfv vx cv
      cmul co cmin co cdiv co cmpt ccnv vx cc0 c1 cabs cmin ccom cbl cfv co cT
      vx cv cmin co c1 cT ccj cfv vx cv cmul co cmin co cdiv co cmpt wceq wa
      wph cc0 c1 cabs cmin ccom cbl cfv co cc0 c1 cabs cmin ccom cbl cfv co vx
      cc0 c1 cabs cmin ccom cbl cfv co cT vx cv cmin co c1 cT ccj cfv vx cv
      cmul co cmin co cdiv co cmpt wf cc0 c1 cabs cmin ccom cbl cfv co cc0 c1
      cabs cmin ccom cbl cfv co vx cc0 c1 cabs cmin ccom cbl cfv co cT vx cv
      cmin co c1 cT ccj cfv vx cv cmul co cmin co cdiv co cmpt wf wph vx cT
      rmanmob.t rmanmobf wph vx cT rmanmob.t rmanmobf jca wph vx cc0 c1 cabs
      cmin ccom cbl cfv co cT vx cv cmin co c1 cT ccj cfv vx cv cmul co cmin
      co cdiv co cmpt vx cc0 c1 cabs cmin ccom cbl cfv co cT vx cv cmin co c1
      cT ccj cfv vx cv cmul co cmin co cdiv co cmpt ccom cid cc0 c1 cabs cmin
      ccom cbl cfv co cres wceq vx cc0 c1 cabs cmin ccom cbl cfv co cT vx cv
      cmin co c1 cT ccj cfv vx cv cmul co cmin co cdiv co cmpt vx cc0 c1 cabs
      cmin ccom cbl cfv co cT vx cv cmin co c1 cT ccj cfv vx cv cmul co cmin
      co cdiv co cmpt ccom cid cc0 c1 cabs cmin ccom cbl cfv co cres wceq wph
      vx cT rmanmob.t rmanmobid wph vx cT rmanmob.t rmanmobid jca cc0 c1 cabs
      cmin ccom cbl cfv co cc0 c1 cabs cmin ccom cbl cfv co vx cc0 c1 cabs
      cmin ccom cbl cfv co cT vx cv cmin co c1 cT ccj cfv vx cv cmul co cmin
      co cdiv co cmpt vx cc0 c1 cabs cmin ccom cbl cfv co cT vx cv cmin co c1
      cT ccj cfv vx cv cmul co cmin co cdiv co cmpt fcof1o syl2anc simpld $.
  $( The transformation is its own inverse. $)
  rmanmobv $p |- ( ph -> `' ( x e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> ( ( T -
    x ) / ( 1 - ( ( * ` T ) x. x ) ) ) ) = ( x e. ( 0 ( ball ` ( abs o. - ) )
    1 ) |-> ( ( T - x ) / ( 1 - ( ( * ` T ) x. x ) ) ) ) ) $=
    wph cc0 c1 cabs cmin ccom cbl cfv co cc0 c1 cabs cmin ccom cbl cfv co vx
      cc0 c1 cabs cmin ccom cbl cfv co cT vx cv cmin co c1 cT ccj cfv vx cv
      cmul co cmin co cdiv co cmpt wf1o vx cc0 c1 cabs cmin ccom cbl cfv co cT
      vx cv cmin co c1 cT ccj cfv vx cv cmul co cmin co cdiv co cmpt ccnv vx
      cc0 c1 cabs cmin ccom cbl cfv co cT vx cv cmin co c1 cT ccj cfv vx cv
      cmul co cmin co cdiv co cmpt wceq wph cc0 c1 cabs cmin ccom cbl cfv co
      cc0 c1 cabs cmin ccom cbl cfv co vx cc0 c1 cabs cmin ccom cbl cfv co cT
      vx cv cmin co c1 cT ccj cfv vx cv cmul co cmin co cdiv co cmpt wf cc0 c1
      cabs cmin ccom cbl cfv co cc0 c1 cabs cmin ccom cbl cfv co vx cc0 c1
      cabs cmin ccom cbl cfv co cT vx cv cmin co c1 cT ccj cfv vx cv cmul co
      cmin co cdiv co cmpt wf wa vx cc0 c1 cabs cmin ccom cbl cfv co cT vx cv
      cmin co c1 cT ccj cfv vx cv cmul co cmin co cdiv co cmpt vx cc0 c1 cabs
      cmin ccom cbl cfv co cT vx cv cmin co c1 cT ccj cfv vx cv cmul co cmin
      co cdiv co cmpt ccom cid cc0 c1 cabs cmin ccom cbl cfv co cres wceq vx
      cc0 c1 cabs cmin ccom cbl cfv co cT vx cv cmin co c1 cT ccj cfv vx cv
      cmul co cmin co cdiv co cmpt vx cc0 c1 cabs cmin ccom cbl cfv co cT vx
      cv cmin co c1 cT ccj cfv vx cv cmul co cmin co cdiv co cmpt ccom cid cc0
      c1 cabs cmin ccom cbl cfv co cres wceq wa cc0 c1 cabs cmin ccom cbl cfv
      co cc0 c1 cabs cmin ccom cbl cfv co vx cc0 c1 cabs cmin ccom cbl cfv co
      cT vx cv cmin co c1 cT ccj cfv vx cv cmul co cmin co cdiv co cmpt wf1o
      vx cc0 c1 cabs cmin ccom cbl cfv co cT vx cv cmin co c1 cT ccj cfv vx cv
      cmul co cmin co cdiv co cmpt ccnv vx cc0 c1 cabs cmin ccom cbl cfv co cT
      vx cv cmin co c1 cT ccj cfv vx cv cmul co cmin co cdiv co cmpt wceq wa
      wph cc0 c1 cabs cmin ccom cbl cfv co cc0 c1 cabs cmin ccom cbl cfv co vx
      cc0 c1 cabs cmin ccom cbl cfv co cT vx cv cmin co c1 cT ccj cfv vx cv
      cmul co cmin co cdiv co cmpt wf cc0 c1 cabs cmin ccom cbl cfv co cc0 c1
      cabs cmin ccom cbl cfv co vx cc0 c1 cabs cmin ccom cbl cfv co cT vx cv
      cmin co c1 cT ccj cfv vx cv cmul co cmin co cdiv co cmpt wf wph vx cT
      rmanmob.t rmanmobf wph vx cT rmanmob.t rmanmobf jca wph vx cc0 c1 cabs
      cmin ccom cbl cfv co cT vx cv cmin co c1 cT ccj cfv vx cv cmul co cmin
      co cdiv co cmpt vx cc0 c1 cabs cmin ccom cbl cfv co cT vx cv cmin co c1
      cT ccj cfv vx cv cmul co cmin co cdiv co cmpt ccom cid cc0 c1 cabs cmin
      ccom cbl cfv co cres wceq vx cc0 c1 cabs cmin ccom cbl cfv co cT vx cv
      cmin co c1 cT ccj cfv vx cv cmul co cmin co cdiv co cmpt vx cc0 c1 cabs
      cmin ccom cbl cfv co cT vx cv cmin co c1 cT ccj cfv vx cv cmul co cmin
      co cdiv co cmpt ccom cid cc0 c1 cabs cmin ccom cbl cfv co cres wceq wph
      vx cT rmanmob.t rmanmobid wph vx cT rmanmob.t rmanmobid jca cc0 c1 cabs
      cmin ccom cbl cfv co cc0 c1 cabs cmin ccom cbl cfv co vx cc0 c1 cabs
      cmin ccom cbl cfv co cT vx cv cmin co c1 cT ccj cfv vx cv cmul co cmin
      co cdiv co cmpt vx cc0 c1 cabs cmin ccom cbl cfv co cT vx cv cmin co c1
      cT ccj cfv vx cv cmul co cmin co cdiv co cmpt fcof1o syl2anc simprd $.
  $( Complex quotient rule on the unit disk for the involution with a complex
    parameter. $)
  rmanmobd $p |- ( ph -> ( CC _D ( x e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> (
    ( T - x ) / ( 1 - ( ( * ` T ) x. x ) ) ) ) ) = ( x e. ( 0 ( ball ` ( abs
    o. - ) ) 1 ) |-> ( ( ( ( 0 - 1 ) x. ( 1 - ( ( * ` T ) x. x ) ) ) - ( ( 0 -
    ( ( * ` T ) x. 1 ) ) x. ( T - x ) ) ) / ( ( 1 - ( ( * ` T ) x. x ) ) ^ 2 )
    ) ) ) $=
    wph vx cT vx cv cmin co cc0 c1 cmin co c1 cT ccj cfv vx cv cmul co cmin co
      cc0 cT ccj cfv c1 cmul co cmin co cc cc cc0 c1 cabs cmin ccom cbl cfv co
      cc cr cc cpr wcel wph cnelprrecn a1i wph vx cv cc0 c1 cabs cmin ccom cbl
      cfv co wcel wa cT vx cv wph cT cc wcel vx cv cc0 c1 cabs cmin ccom cbl
      cfv co wcel wph cT cc wcel cT cabs cfv c1 clt wbr wph cT cc0 c1 cabs
      cmin ccom cbl cfv co wcel cT cc wcel cT cabs cfv c1 clt wbr wa rmanmob.t
      cT rmdkbel sylib simpld adantr wph vx cv cc0 c1 cabs cmin ccom cbl cfv
      co wcel wa vx cv cc wcel vx cv cabs cfv c1 clt wbr wph vx cv cc0 c1 cabs
      cmin ccom cbl cfv co wcel wa vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel
      vx cv cc wcel vx cv cabs cfv c1 clt wbr wa wph vx cv cc0 c1 cabs cmin
      ccom cbl cfv co wcel simpr vx cv rmdkbel sylib simpld subcld wph vx cv
      cc0 c1 cabs cmin ccom cbl cfv co wcel wa cc0 c1 wph vx cv cc0 c1 cabs
      cmin ccom cbl cfv co wcel wa 0cnd wph vx cv cc0 c1 cabs cmin ccom cbl
      cfv co wcel wa 1cnd subcld wph vx cT cc0 vx cv c1 cc cc cc cc0 c1 cabs
      cmin ccom cbl cfv co cc cr cc cpr wcel wph cnelprrecn a1i wph cT cc wcel
      vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel wph cT cc wcel cT cabs cfv
      c1 clt wbr wph cT cc0 c1 cabs cmin ccom cbl cfv co wcel cT cc wcel cT
      cabs cfv c1 clt wbr wa rmanmob.t cT rmdkbel sylib simpld adantr wph vx
      cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa 0cnd wph vx cc0 c1 cabs cmin
      ccom cbl cfv co cT cc cc cr cc cpr wcel wph cnelprrecn a1i cc0 c1 cabs
      cmin ccom cbl cfv co ccnfld ctopn cfv cc crest co wcel wph cc0 c1 cabs
      cmin ccom cbl cfv co ccnfld ctopn cfv ccnfld ctopn cfv cc crest co
      rmdkbop ccnfld ctopn cfv ctop wcel ccnfld ctopn cfv cc crest co ccnfld
      ctopn cfv wceq ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtop ccnfld
      ctopn cfv ctop cc unicntop restid ax-mp eleqtrri a1i wph cT cc wcel cT
      cabs cfv c1 clt wbr wph cT cc0 c1 cabs cmin ccom cbl cfv co wcel cT cc
      wcel cT cabs cfv c1 clt wbr wa rmanmob.t cT rmdkbel sylib simpld
      dvmptconst wph vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa vx cv cc
      wcel vx cv cabs cfv c1 clt wbr wph vx cv cc0 c1 cabs cmin ccom cbl cfv
      co wcel wa vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel vx cv cc wcel vx
      cv cabs cfv c1 clt wbr wa wph vx cv cc0 c1 cabs cmin ccom cbl cfv co
      wcel simpr vx cv rmdkbel sylib simpld wph vx cv cc0 c1 cabs cmin ccom
      cbl cfv co wcel wa 1cnd wph vx cc0 c1 cabs cmin ccom cbl cfv co cc cc cr
      cc cpr wcel wph cnelprrecn a1i cc0 c1 cabs cmin ccom cbl cfv co ccnfld
      ctopn cfv cc crest co wcel wph cc0 c1 cabs cmin ccom cbl cfv co ccnfld
      ctopn cfv ccnfld ctopn cfv cc crest co rmdkbop ccnfld ctopn cfv ctop
      wcel ccnfld ctopn cfv cc crest co ccnfld ctopn cfv wceq ccnfld ctopn cfv
      ccnfld ctopn cfv eqid cnfldtop ccnfld ctopn cfv ctop cc unicntop restid
      ax-mp eleqtrri a1i dvmptidg dvmptsub wph vx cv cc0 c1 cabs cmin ccom cbl
      cfv co wcel wa c1 cT ccj cfv vx cv cmul co cmin co cc cc0 wph vx cv cc0
      c1 cabs cmin ccom cbl cfv co wcel wa c1 cT ccj cfv vx cv cmul co wph vx
      cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa 1cnd wph vx cv cc0 c1 cabs
      cmin ccom cbl cfv co wcel wa cT ccj cfv vx cv wph cT ccj cfv cc wcel vx
      cv cc0 c1 cabs cmin ccom cbl cfv co wcel wph cT wph cT cc wcel cT cabs
      cfv c1 clt wbr wph cT cc0 c1 cabs cmin ccom cbl cfv co wcel cT cc wcel
      cT cabs cfv c1 clt wbr wa rmanmob.t cT rmdkbel sylib simpld cjcld adantr
      wph vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa vx cv cc wcel vx cv
      cabs cfv c1 clt wbr wph vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa
      vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel vx cv cc wcel vx cv cabs cfv
      c1 clt wbr wa wph vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel simpr vx
      cv rmdkbel sylib simpld mulcld subcld wph vx cv cc0 c1 cabs cmin ccom
      cbl cfv co wcel wa cT vx cv wph cT cc0 c1 cabs cmin ccom cbl cfv co wcel
      vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel rmanmob.t adantr wph vx cv
      cc0 c1 cabs cmin ccom cbl cfv co wcel simpr rmanmcd eldifsnd wph vx cv
      cc0 c1 cabs cmin ccom cbl cfv co wcel wa cc0 cT ccj cfv c1 cmul co wph
      vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa 0cnd wph vx cv cc0 c1
      cabs cmin ccom cbl cfv co wcel wa cT ccj cfv c1 wph cT ccj cfv cc wcel
      vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel wph cT wph cT cc wcel cT
      cabs cfv c1 clt wbr wph cT cc0 c1 cabs cmin ccom cbl cfv co wcel cT cc
      wcel cT cabs cfv c1 clt wbr wa rmanmob.t cT rmdkbel sylib simpld cjcld
      adantr wph vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa 1cnd mulcld
      subcld wph vx c1 cc0 cT ccj cfv vx cv cmul co cT ccj cfv c1 cmul co cc
      cc cc cc0 c1 cabs cmin ccom cbl cfv co cc cr cc cpr wcel wph cnelprrecn
      a1i wph vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa 1cnd wph vx cv
      cc0 c1 cabs cmin ccom cbl cfv co wcel wa 0cnd wph vx cc0 c1 cabs cmin
      ccom cbl cfv co c1 cc cc cr cc cpr wcel wph cnelprrecn a1i cc0 c1 cabs
      cmin ccom cbl cfv co ccnfld ctopn cfv cc crest co wcel wph cc0 c1 cabs
      cmin ccom cbl cfv co ccnfld ctopn cfv ccnfld ctopn cfv cc crest co
      rmdkbop ccnfld ctopn cfv ctop wcel ccnfld ctopn cfv cc crest co ccnfld
      ctopn cfv wceq ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtop ccnfld
      ctopn cfv ctop cc unicntop restid ax-mp eleqtrri a1i wph 1cnd dvmptconst
      wph vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa cT ccj cfv vx cv wph
      cT ccj cfv cc wcel vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel wph cT
      wph cT cc wcel cT cabs cfv c1 clt wbr wph cT cc0 c1 cabs cmin ccom cbl
      cfv co wcel cT cc wcel cT cabs cfv c1 clt wbr wa rmanmob.t cT rmdkbel
      sylib simpld cjcld adantr wph vx cv cc0 c1 cabs cmin ccom cbl cfv co
      wcel wa vx cv cc wcel vx cv cabs cfv c1 clt wbr wph vx cv cc0 c1 cabs
      cmin ccom cbl cfv co wcel wa vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel
      vx cv cc wcel vx cv cabs cfv c1 clt wbr wa wph vx cv cc0 c1 cabs cmin
      ccom cbl cfv co wcel simpr vx cv rmdkbel sylib simpld mulcld wph vx cv
      cc0 c1 cabs cmin ccom cbl cfv co wcel wa cT ccj cfv c1 wph cT ccj cfv cc
      wcel vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel wph cT wph cT cc wcel
      cT cabs cfv c1 clt wbr wph cT cc0 c1 cabs cmin ccom cbl cfv co wcel cT
      cc wcel cT cabs cfv c1 clt wbr wa rmanmob.t cT rmdkbel sylib simpld
      cjcld adantr wph vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa 1cnd
      mulcld wph vx vx cv c1 cT ccj cfv cc cc cc0 c1 cabs cmin ccom cbl cfv co
      cc cr cc cpr wcel wph cnelprrecn a1i wph vx cv cc0 c1 cabs cmin ccom cbl
      cfv co wcel wa vx cv cc wcel vx cv cabs cfv c1 clt wbr wph vx cv cc0 c1
      cabs cmin ccom cbl cfv co wcel wa vx cv cc0 c1 cabs cmin ccom cbl cfv co
      wcel vx cv cc wcel vx cv cabs cfv c1 clt wbr wa wph vx cv cc0 c1 cabs
      cmin ccom cbl cfv co wcel simpr vx cv rmdkbel sylib simpld wph vx cv cc0
      c1 cabs cmin ccom cbl cfv co wcel wa 1cnd wph vx cc0 c1 cabs cmin ccom
      cbl cfv co cc cc cr cc cpr wcel wph cnelprrecn a1i cc0 c1 cabs cmin ccom
      cbl cfv co ccnfld ctopn cfv cc crest co wcel wph cc0 c1 cabs cmin ccom
      cbl cfv co ccnfld ctopn cfv ccnfld ctopn cfv cc crest co rmdkbop ccnfld
      ctopn cfv ctop wcel ccnfld ctopn cfv cc crest co ccnfld ctopn cfv wceq
      ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtop ccnfld ctopn cfv ctop cc
      unicntop restid ax-mp eleqtrri a1i dvmptidg wph cT wph cT cc wcel cT
      cabs cfv c1 clt wbr wph cT cc0 c1 cabs cmin ccom cbl cfv co wcel cT cc
      wcel cT cabs cfv c1 clt wbr wa rmanmob.t cT rmdkbel sylib simpld cjcld
      dvmptcmul dvmptsub dvmptdiv $.
  $( The complex-parameter Mobius involution is holomorphic on the unit disk.
    $)
  rmanmobh $p |- ( ph -> ( 0 ( ball ` ( abs o. - ) ) 1 ) C_ dom ( CC _D ( x e.
    ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> ( ( T - x ) / ( 1 - ( ( * ` T ) x. x )
    ) ) ) ) ) $=
    wph cc0 c1 cabs cmin ccom cbl cfv co cc0 c1 cabs cmin ccom cbl cfv co cc
      vx cc0 c1 cabs cmin ccom cbl cfv co cT vx cv cmin co c1 cT ccj cfv vx cv
      cmul co cmin co cdiv co cmpt cdv co cdm cc0 c1 cabs cmin ccom cbl cfv co
      ssid wph cc vx cc0 c1 cabs cmin ccom cbl cfv co cT vx cv cmin co c1 cT
      ccj cfv vx cv cmul co cmin co cdiv co cmpt cdv co cdm vx cc0 c1 cabs
      cmin ccom cbl cfv co cc0 c1 cmin co c1 cT ccj cfv vx cv cmul co cmin co
      cmul co cc0 cT ccj cfv c1 cmul co cmin co cT vx cv cmin co cmul co cmin
      co c1 cT ccj cfv vx cv cmul co cmin co c2 cexp co cdiv co cmpt cdm cc0
      c1 cabs cmin ccom cbl cfv co wph cc vx cc0 c1 cabs cmin ccom cbl cfv co
      cT vx cv cmin co c1 cT ccj cfv vx cv cmul co cmin co cdiv co cmpt cdv co
      vx cc0 c1 cabs cmin ccom cbl cfv co cc0 c1 cmin co c1 cT ccj cfv vx cv
      cmul co cmin co cmul co cc0 cT ccj cfv c1 cmul co cmin co cT vx cv cmin
      co cmul co cmin co c1 cT ccj cfv vx cv cmul co cmin co c2 cexp co cdiv
      co cmpt wph vx cT rmanmob.t rmanmobd dmeqd wph vx vx cc0 c1 cabs cmin
      ccom cbl cfv co cc0 c1 cmin co c1 cT ccj cfv vx cv cmul co cmin co cmul
      co cc0 cT ccj cfv c1 cmul co cmin co cT vx cv cmin co cmul co cmin co c1
      cT ccj cfv vx cv cmul co cmin co c2 cexp co cdiv co cmpt cc0 c1 cabs
      cmin ccom cbl cfv co cc0 c1 cmin co c1 cT ccj cfv vx cv cmul co cmin co
      cmul co cc0 cT ccj cfv c1 cmul co cmin co cT vx cv cmin co cmul co cmin
      co c1 cT ccj cfv vx cv cmul co cmin co c2 cexp co cdiv co cc vx cc0 c1
      cabs cmin ccom cbl cfv co cc0 c1 cmin co c1 cT ccj cfv vx cv cmul co
      cmin co cmul co cc0 cT ccj cfv c1 cmul co cmin co cT vx cv cmin co cmul
      co cmin co c1 cT ccj cfv vx cv cmul co cmin co c2 cexp co cdiv co cmpt
      eqid wph vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa cc0 c1 cmin co
      c1 cT ccj cfv vx cv cmul co cmin co cmul co cc0 cT ccj cfv c1 cmul co
      cmin co cT vx cv cmin co cmul co cmin co c1 cT ccj cfv vx cv cmul co
      cmin co c2 cexp co wph vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa
      cc0 c1 cmin co c1 cT ccj cfv vx cv cmul co cmin co cmul co cc0 cT ccj
      cfv c1 cmul co cmin co cT vx cv cmin co cmul co wph vx cv cc0 c1 cabs
      cmin ccom cbl cfv co wcel wa cc0 c1 cmin co c1 cT ccj cfv vx cv cmul co
      cmin co wph vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa cc0 c1 wph vx
      cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa 0cnd wph vx cv cc0 c1 cabs
      cmin ccom cbl cfv co wcel wa 1cnd subcld wph vx cv cc0 c1 cabs cmin ccom
      cbl cfv co wcel wa c1 cT ccj cfv vx cv cmul co wph vx cv cc0 c1 cabs
      cmin ccom cbl cfv co wcel wa 1cnd wph vx cv cc0 c1 cabs cmin ccom cbl
      cfv co wcel wa cT ccj cfv vx cv wph cT ccj cfv cc wcel vx cv cc0 c1 cabs
      cmin ccom cbl cfv co wcel wph cT wph cT cc wcel cT cabs cfv c1 clt wbr
      wph cT cc0 c1 cabs cmin ccom cbl cfv co wcel cT cc wcel cT cabs cfv c1
      clt wbr wa rmanmob.t cT rmdkbel sylib simpld cjcld adantr wph vx cv cc0
      c1 cabs cmin ccom cbl cfv co wcel wa vx cv cc wcel vx cv cabs cfv c1 clt
      wbr wph vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa vx cv cc0 c1 cabs
      cmin ccom cbl cfv co wcel vx cv cc wcel vx cv cabs cfv c1 clt wbr wa wph
      vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel simpr vx cv rmdkbel sylib
      simpld mulcld subcld mulcld wph vx cv cc0 c1 cabs cmin ccom cbl cfv co
      wcel wa cc0 cT ccj cfv c1 cmul co cmin co cT vx cv cmin co wph vx cv cc0
      c1 cabs cmin ccom cbl cfv co wcel wa cc0 cT ccj cfv c1 cmul co wph vx cv
      cc0 c1 cabs cmin ccom cbl cfv co wcel wa 0cnd wph vx cv cc0 c1 cabs cmin
      ccom cbl cfv co wcel wa cT ccj cfv c1 wph cT ccj cfv cc wcel vx cv cc0
      c1 cabs cmin ccom cbl cfv co wcel wph cT wph cT cc wcel cT cabs cfv c1
      clt wbr wph cT cc0 c1 cabs cmin ccom cbl cfv co wcel cT cc wcel cT cabs
      cfv c1 clt wbr wa rmanmob.t cT rmdkbel sylib simpld cjcld adantr wph vx
      cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa 1cnd mulcld subcld wph vx cv
      cc0 c1 cabs cmin ccom cbl cfv co wcel wa cT vx cv wph cT cc wcel vx cv
      cc0 c1 cabs cmin ccom cbl cfv co wcel wph cT cc wcel cT cabs cfv c1 clt
      wbr wph cT cc0 c1 cabs cmin ccom cbl cfv co wcel cT cc wcel cT cabs cfv
      c1 clt wbr wa rmanmob.t cT rmdkbel sylib simpld adantr wph vx cv cc0 c1
      cabs cmin ccom cbl cfv co wcel wa vx cv cc wcel vx cv cabs cfv c1 clt
      wbr wph vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa vx cv cc0 c1 cabs
      cmin ccom cbl cfv co wcel vx cv cc wcel vx cv cabs cfv c1 clt wbr wa wph
      vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel simpr vx cv rmdkbel sylib
      simpld subcld mulcld subcld wph vx cv cc0 c1 cabs cmin ccom cbl cfv co
      wcel wa c1 cT ccj cfv vx cv cmul co cmin co wph vx cv cc0 c1 cabs cmin
      ccom cbl cfv co wcel wa c1 cT ccj cfv vx cv cmul co wph vx cv cc0 c1
      cabs cmin ccom cbl cfv co wcel wa 1cnd wph vx cv cc0 c1 cabs cmin ccom
      cbl cfv co wcel wa cT ccj cfv vx cv wph cT ccj cfv cc wcel vx cv cc0 c1
      cabs cmin ccom cbl cfv co wcel wph cT wph cT cc wcel cT cabs cfv c1 clt
      wbr wph cT cc0 c1 cabs cmin ccom cbl cfv co wcel cT cc wcel cT cabs cfv
      c1 clt wbr wa rmanmob.t cT rmdkbel sylib simpld cjcld adantr wph vx cv
      cc0 c1 cabs cmin ccom cbl cfv co wcel wa vx cv cc wcel vx cv cabs cfv c1
      clt wbr wph vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa vx cv cc0 c1
      cabs cmin ccom cbl cfv co wcel vx cv cc wcel vx cv cabs cfv c1 clt wbr
      wa wph vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel simpr vx cv rmdkbel
      sylib simpld mulcld subcld sqcld wph vx cv cc0 c1 cabs cmin ccom cbl cfv
      co wcel wa c1 cT ccj cfv vx cv cmul co cmin co c2 cexp co cc0 wne c1 cT
      ccj cfv vx cv cmul co cmin co cc0 wne wph vx cv cc0 c1 cabs cmin ccom
      cbl cfv co wcel wa cT vx cv wph cT cc0 c1 cabs cmin ccom cbl cfv co wcel
      vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel rmanmob.t adantr wph vx cv
      cc0 c1 cabs cmin ccom cbl cfv co wcel simpr rmanmcd wph vx cv cc0 c1
      cabs cmin ccom cbl cfv co wcel wa c1 cT ccj cfv vx cv cmul co cmin co cc
      wcel c1 cT ccj cfv vx cv cmul co cmin co c2 cexp co cc0 wne c1 cT ccj
      cfv vx cv cmul co cmin co cc0 wne wb wph vx cv cc0 c1 cabs cmin ccom cbl
      cfv co wcel wa c1 cT ccj cfv vx cv cmul co wph vx cv cc0 c1 cabs cmin
      ccom cbl cfv co wcel wa 1cnd wph vx cv cc0 c1 cabs cmin ccom cbl cfv co
      wcel wa cT ccj cfv vx cv wph cT ccj cfv cc wcel vx cv cc0 c1 cabs cmin
      ccom cbl cfv co wcel wph cT wph cT cc wcel cT cabs cfv c1 clt wbr wph cT
      cc0 c1 cabs cmin ccom cbl cfv co wcel cT cc wcel cT cabs cfv c1 clt wbr
      wa rmanmob.t cT rmdkbel sylib simpld cjcld adantr wph vx cv cc0 c1 cabs
      cmin ccom cbl cfv co wcel wa vx cv cc wcel vx cv cabs cfv c1 clt wbr wph
      vx cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa vx cv cc0 c1 cabs cmin
      ccom cbl cfv co wcel vx cv cc wcel vx cv cabs cfv c1 clt wbr wa wph vx
      cv cc0 c1 cabs cmin ccom cbl cfv co wcel simpr vx cv rmdkbel sylib
      simpld mulcld subcld c1 cT ccj cfv vx cv cmul co cmin co sqne0 syl
      mpbird divcld dmmptd eqtrd sseqtrrid $.
  $( For each disk point a biholomorphic disk automorphism exchanges it with
    the origin. $)
  rmanmob $p |- ( ph -> ( ( x e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> ( ( T - x
    ) / ( 1 - ( ( * ` T ) x. x ) ) ) ) : ( 0 ( ball ` ( abs o. - ) ) 1 )
    -1-1-onto-> ( 0 ( ball ` ( abs o. - ) ) 1 ) /\ ( 0 ( ball ` ( abs o. - ) )
    1 ) C_ dom ( CC _D ( x e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> ( ( T - x )
    / ( 1 - ( ( * ` T ) x. x ) ) ) ) ) /\ ( 0 ( ball ` ( abs o. - ) ) 1 ) C_
    dom ( CC _D `' ( x e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> ( ( T - x ) / (
    1 - ( ( * ` T ) x. x ) ) ) ) ) ) ) $=
    wph cc0 c1 cabs cmin ccom cbl cfv co cc0 c1 cabs cmin ccom cbl cfv co vx
      cc0 c1 cabs cmin ccom cbl cfv co cT vx cv cmin co c1 cT ccj cfv vx cv
      cmul co cmin co cdiv co cmpt wf1o cc0 c1 cabs cmin ccom cbl cfv co cc vx
      cc0 c1 cabs cmin ccom cbl cfv co cT vx cv cmin co c1 cT ccj cfv vx cv
      cmul co cmin co cdiv co cmpt cdv co cdm wss cc0 c1 cabs cmin ccom cbl
      cfv co cc vx cc0 c1 cabs cmin ccom cbl cfv co cT vx cv cmin co c1 cT ccj
      cfv vx cv cmul co cmin co cdiv co cmpt ccnv cdv co cdm wss wph vx cT
      rmanmob.t rmanmobi wph vx cT rmanmob.t rmanmobh wph cc0 c1 cabs cmin
      ccom cbl cfv co cc vx cc0 c1 cabs cmin ccom cbl cfv co cT vx cv cmin co
      c1 cT ccj cfv vx cv cmul co cmin co cdiv co cmpt cdv co cdm cc vx cc0 c1
      cabs cmin ccom cbl cfv co cT vx cv cmin co c1 cT ccj cfv vx cv cmul co
      cmin co cdiv co cmpt ccnv cdv co cdm wph vx cT rmanmob.t rmanmobh wph cc
      vx cc0 c1 cabs cmin ccom cbl cfv co cT vx cv cmin co c1 cT ccj cfv vx cv
      cmul co cmin co cdiv co cmpt ccnv cdv co cc vx cc0 c1 cabs cmin ccom cbl
      cfv co cT vx cv cmin co c1 cT ccj cfv vx cv cmul co cmin co cdiv co cmpt
      cdv co wph vx cc0 c1 cabs cmin ccom cbl cfv co cT vx cv cmin co c1 cT
      ccj cfv vx cv cmul co cmin co cdiv co cmpt ccnv vx cc0 c1 cabs cmin ccom
      cbl cfv co cT vx cv cmin co c1 cT ccj cfv vx cv cmul co cmin co cdiv co
      cmpt cc cdv wph vx cT rmanmob.t rmanmobv oveq2d dmeqd sseqtrrd 3jca $.
$}

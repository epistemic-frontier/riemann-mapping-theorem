${
  $d x v $.
  $d x Z $.
  $d x R $.
  $d x ph $.
  $d v Z $.
  $d v R $.
  rmanea.1 $e |- ( ph -> Z e. CC ) $.
  rmanea.2 $e |- ( ph -> R e. RR+ ) $.
  $( The affine map from the unit disk to the chosen disk. $)
  rmaneaf $p |- ( ph -> ( x e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> ( Z + ( R
    x. x ) ) ) : ( 0 ( ball ` ( abs o. - ) ) 1 ) --> ( Z ( ball ` ( abs o. - )
    ) R ) ) $=
    wph cc0 c1 cabs cmin ccom cbl cfv co cZ cR cabs cmin ccom cbl cfv co vx vv
      cv cabs cfv c1 clt wbr vv cc crab cZ cR vx cv cmul co caddc co cmpt wf
      cc0 c1 cabs cmin ccom cbl cfv co cZ cR cabs cmin ccom cbl cfv co vx cc0
      c1 cabs cmin ccom cbl cfv co cZ cR vx cv cmul co caddc co cmpt wf wph vv
      cv cabs cfv c1 clt wbr vv cc crab cZ cR cabs cmin ccom cbl cfv co vx vv
      cv cabs cfv c1 clt wbr vv cc crab cZ cR vx cv cmul co caddc co cmpt wf
      cc0 c1 cabs cmin ccom cbl cfv co cZ cR cabs cmin ccom cbl cfv co vx vv
      cv cabs cfv c1 clt wbr vv cc crab cZ cR vx cv cmul co caddc co cmpt wf
      wph vx vv cZ cR rmanea.1 rmanea.2 rmanbg vv cv cabs cfv c1 clt wbr vv cc
      crab cc0 c1 cabs cmin ccom cbl cfv co cZ cR cabs cmin ccom cbl cfv co vx
      vv cv cabs cfv c1 clt wbr vv cc crab cZ cR vx cv cmul co caddc co cmpt
      vv rmdkeq feq2i sylib cc0 c1 cabs cmin ccom cbl cfv co cZ cR cabs cmin
      ccom cbl cfv co vx vv cv cabs cfv c1 clt wbr vv cc crab cZ cR vx cv cmul
      co caddc co cmpt vx cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx cv cmul co
      caddc co cmpt vx vv cv cabs cfv c1 clt wbr vv cc crab cc0 c1 cabs cmin
      ccom cbl cfv co cZ cR vx cv cmul co caddc co vv rmdkeq mpteq1i feq1i
      sylib $.
  $( Holomorphicity of the affine source transformation. $)
  rmaneah $p |- ( ph -> ( 0 ( ball ` ( abs o. - ) ) 1 ) C_ dom ( CC _D ( x e.
    ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> ( Z + ( R x. x ) ) ) ) ) $=
    wph cR cc0 c1 cabs cmin ccom cbl cfv co vx cc0 c1 cabs cmin ccom cbl cfv
      co cZ cR vx cv cmul co caddc co cmpt wph vx cZ cR cc0 c1 cabs cmin ccom
      cbl cfv co cc0 c1 cabs cmin ccom cbl cfv co ccnfld ctopn cfv wcel wph
      rmdkbop a1i rmanea.1 wph cR rmanea.2 rpcnd rmanlind wph cR rmanea.2
      rpcnd rmandvc $.
  $( Derivative of the affine map at zero. $)
  rmanead $p |- ( ph -> ( ( CC _D ( x e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> (
    Z + ( R x. x ) ) ) ) ` 0 ) = R ) $=
    wph cR cc0 c1 cabs cmin ccom cbl cfv co vx cc0 c1 cabs cmin ccom cbl cfv
      co cZ cR vx cv cmul co caddc co cmpt cc0 wph vx cZ cR cc0 c1 cabs cmin
      ccom cbl cfv co cc0 c1 cabs cmin ccom cbl cfv co ccnfld ctopn cfv wcel
      wph rmdkbop a1i rmanea.1 wph cR rmanea.2 rpcnd rmanlind wph cR rmanea.2
      rpcnd cc0 cc0 c1 cabs cmin ccom cbl cfv co wcel wph rmdkb0 a1i rmandvcv
      $.
  $( The affine map sends zero to the chosen point. $)
  rmaneaz $p |- ( ph -> ( ( x e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> ( Z + ( R
    x. x ) ) ) ` 0 ) = Z ) $=
    wph cc0 vx cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx cv cmul co caddc co
      cmpt cfv cZ cR cc0 cmul co caddc co cZ wph vx cc0 cZ cR vx cv cmul co
      caddc co cZ cR cc0 cmul co caddc co cc0 c1 cabs cmin ccom cbl cfv co vx
      cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx cv cmul co caddc co cmpt cc vx
      cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx cv cmul co caddc co cmpt eqid
      vx cv cc0 wceq cR vx cv cmul co cR cc0 cmul co cZ caddc vx cv cc0 cR
      cmul oveq2 oveq2d cc0 cc0 c1 cabs cmin ccom cbl cfv co wcel wph rmdkb0
      a1i wph cZ cR cc0 cmul co caddc co cZ cc wph cZ cR cc0 cmul co caddc co
      cZ cc0 caddc co cZ wph cR cc0 cmul co cc0 cZ caddc wph cR wph cR
      rmanea.2 rpcnd mul01d oveq2d wph cZ rmanea.1 addridd eqtrd rmanea.1
      eqeltrd fvmptd3 wph cZ cR cc0 cmul co caddc co cZ cc0 caddc co cZ wph cR
      cc0 cmul co cc0 cZ caddc wph cR wph cR rmanea.2 rpcnd mul01d oveq2d wph
      cZ rmanea.1 addridd eqtrd eqtrd $.
$}

${
  $d h F $.
  rmane8.1 $e |- ( ph -> A. h e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m ( 0 (
    ball ` ( abs o. - ) ) 1 ) ) ( ( 0 ( ball ` ( abs o. - ) ) 1 ) C_ dom ( CC
    _D h ) -> ( abs ` ( ( CC _D h ) ` 0 ) ) <_ 8 ) ) $.
  rmane8.2 $e |- ( ph -> F : ( 0 ( ball ` ( abs o. - ) ) 1 ) --> ( 0 ( ball `
    ( abs o. - ) ) 1 ) ) $.
  rmane8.3 $e |- ( ph -> ( 0 ( ball ` ( abs o. - ) ) 1 ) C_ dom ( CC _D F ) )
    $.
  $( Specialize the assumed origin derivative bound to a holomorphic disk
    self-map. $)
  rmane8 $p |- ( ph -> ( abs ` ( ( CC _D F ) ` 0 ) ) <_ 8 ) $=
    wph cc0 c1 cabs cmin ccom cbl cfv co cc cF cdv co cdm wss cc0 cc cF cdv co
      cfv cabs cfv c8 cle wbr rmane8.3 wph cc0 c1 cabs cmin ccom cbl cfv co cc
      vh cv cdv co cdm wss cc0 cc vh cv cdv co cfv cabs cfv c8 cle wbr wi cc0
      c1 cabs cmin ccom cbl cfv co cc cF cdv co cdm wss cc0 cc cF cdv co cfv
      cabs cfv c8 cle wbr wi vh cc0 c1 cabs cmin ccom cbl cfv co cc0 c1 cabs
      cmin ccom cbl cfv co cmap co cF vh cv cF wceq cc0 c1 cabs cmin ccom cbl
      cfv co cc vh cv cdv co cdm wss cc0 c1 cabs cmin ccom cbl cfv co cc cF
      cdv co cdm wss cc0 cc vh cv cdv co cfv cabs cfv c8 cle wbr cc0 cc cF cdv
      co cfv cabs cfv c8 cle wbr vh cv cF wceq cc vh cv cdv co cdm cc cF cdv
      co cdm cc0 c1 cabs cmin ccom cbl cfv co vh cv cF wceq cc vh cv cdv co cc
      cF cdv co vh cv cF cc cdv oveq2 dmeqd sseq2d vh cv cF wceq cc0 cc vh cv
      cdv co cfv cabs cfv cc0 cc cF cdv co cfv cabs cfv c8 cle vh cv cF wceq
      cc0 cc vh cv cdv co cfv cc0 cc cF cdv co cfv cabs vh cv cF wceq cc0 cc
      vh cv cdv co cc cF cdv co vh cv cF cc cdv oveq2 fveq1d fveq2d breq1d
      imbi12d rmane8.1 wph cc0 c1 cabs cmin ccom cbl cfv co cc0 c1 cabs cmin
      ccom cbl cfv co cF ccnfld ctopn cfv ccnfld ctopn cfv cc0 c1 cabs cmin
      ccom cbl cfv co ccnfld ctopn cfv wcel wph rmdkbop a1i cc0 c1 cabs cmin
      ccom cbl cfv co ccnfld ctopn cfv wcel wph rmdkbop a1i rmane8.2 elmapdd
      rspcdva mpd $.
$}

${
  $d x a r y j $.
  $d x A $.
  $d x D $.
  $d x F $.
  $d x G $.
  $d x T $.
  $d x R $.
  $d x Z $.
  $d a A $.
  $d a D $.
  $d a F $.
  $d a G $.
  $d a T $.
  $d a R $.
  $d a Z $.
  $d r A $.
  $d r D $.
  $d r F $.
  $d r G $.
  $d r T $.
  $d r R $.
  $d r Z $.
  $d y A $.
  $d y D $.
  $d y F $.
  $d y G $.
  $d y T $.
  $d y R $.
  $d y Z $.
  $d j A $.
  $d j D $.
  $d j F $.
  $d j G $.
  $d j T $.
  $d j R $.
  $d j Z $.
  $d x ph $.
  $d a ph $.
  $d j ph $.
  rmaneb.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmaneb.2 $e |- ( ph -> R e. RR+ ) $.
  rmaneb.3 $e |- ( ph -> D C_ A ) $.
  rmaneb.4 $e |- ( ph -> ( Z ( ball ` ( abs o. - ) ) R ) C_ D ) $.
  rmaneb.5 $e |- ( ph -> Z e. A ) $.
  rmaneb.6 $e |- ( ph -> F e. { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m A )
    | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } ) $.
  rmaneb.7 $e |- ( ph -> G e. { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m A )
    | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } ) $.
  rmaneb.8 $e |- ( ph -> T e. RR+ ) $.
  rmaneb.9 $e |- ( ph -> A. y e. D ( abs ` ( ( F ` y ) - ( G ` y ) ) ) < T )
    $.
  $( The rescaled difference, pulled back along the affine map, sends the open
    unit disk into itself. $)
  rmanebf $p |- ( ph -> ( ( a e. A |-> ( ( 1 / T ) x. ( ( F ` a ) - ( G ` a )
    ) ) ) o. ( x e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> ( Z + ( R x. x ) ) ) )
    : ( 0 ( ball ` ( abs o. - ) ) 1 ) --> ( 0 ( ball ` ( abs o. - ) ) 1 ) ) $=
    wph va cA c1 cT cdiv co va cv cF cfv va cv cG cfv cmin co cmul co cmpt vx
      cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx cv cmul co caddc co cmpt ccom
      cc0 c1 cabs cmin ccom cbl cfv co wfn vj cv va cA c1 cT cdiv co va cv cF
      cfv va cv cG cfv cmin co cmul co cmpt vx cc0 c1 cabs cmin ccom cbl cfv
      co cZ cR vx cv cmul co caddc co cmpt ccom cfv cc0 c1 cabs cmin ccom cbl
      cfv co wcel vj cc0 c1 cabs cmin ccom cbl cfv co wral cc0 c1 cabs cmin
      ccom cbl cfv co cc0 c1 cabs cmin ccom cbl cfv co va cA c1 cT cdiv co va
      cv cF cfv va cv cG cfv cmin co cmul co cmpt vx cc0 c1 cabs cmin ccom cbl
      cfv co cZ cR vx cv cmul co caddc co cmpt ccom wf wph cc0 c1 cabs cmin
      ccom cbl cfv co cc va cA c1 cT cdiv co va cv cF cfv va cv cG cfv cmin co
      cmul co cmpt vx cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx cv cmul co
      caddc co cmpt ccom wph cc0 c1 cabs cmin ccom cbl cfv co cA cc va cA c1
      cT cdiv co va cv cF cfv va cv cG cfv cmin co cmul co cmpt vx cc0 c1 cabs
      cmin ccom cbl cfv co cZ cR vx cv cmul co caddc co cmpt wph cA cT cF cG
      vr va rmaneb.6 rmaneb.7 rmaneb.8 rmanef wph cc0 c1 cabs cmin ccom cbl
      cfv co cD cA vx cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx cv cmul co
      caddc co cmpt wph cc0 c1 cabs cmin ccom cbl cfv co cZ cR cabs cmin ccom
      cbl cfv co cD vx cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx cv cmul co
      caddc co cmpt wph vx cR cZ wph cA cc cZ wph cA rmaneb.1 rmanopss
      rmaneb.5 sseldd rmaneb.2 rmaneaf rmaneb.4 fssd rmaneb.3 fssd fcod ffnd
      wph vj cv va cA c1 cT cdiv co va cv cF cfv va cv cG cfv cmin co cmul co
      cmpt vx cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx cv cmul co caddc co
      cmpt ccom cfv cc0 c1 cabs cmin ccom cbl cfv co wcel vj cc0 c1 cabs cmin
      ccom cbl cfv co wph vj cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa vj cv
      va cA c1 cT cdiv co va cv cF cfv va cv cG cfv cmin co cmul co cmpt vx
      cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx cv cmul co caddc co cmpt ccom
      cfv c1 cT cdiv co vj cv vx cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx cv
      cmul co caddc co cmpt cfv cF cfv vj cv vx cc0 c1 cabs cmin ccom cbl cfv
      co cZ cR vx cv cmul co caddc co cmpt cfv cG cfv cmin co cmul co cc0 c1
      cabs cmin ccom cbl cfv co wph vj cv cc0 c1 cabs cmin ccom cbl cfv co
      wcel wa vj cv va cA c1 cT cdiv co va cv cF cfv va cv cG cfv cmin co cmul
      co cmpt vx cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx cv cmul co caddc co
      cmpt ccom cfv vj cv vx cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx cv cmul
      co caddc co cmpt cfv va cA c1 cT cdiv co va cv cF cfv va cv cG cfv cmin
      co cmul co cmpt cfv c1 cT cdiv co vj cv vx cc0 c1 cabs cmin ccom cbl cfv
      co cZ cR vx cv cmul co caddc co cmpt cfv cF cfv vj cv vx cc0 c1 cabs
      cmin ccom cbl cfv co cZ cR vx cv cmul co caddc co cmpt cfv cG cfv cmin
      co cmul co wph vj cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa cc0 c1
      cabs cmin ccom cbl cfv co cA vj cv va cA c1 cT cdiv co va cv cF cfv va
      cv cG cfv cmin co cmul co cmpt vx cc0 c1 cabs cmin ccom cbl cfv co cZ cR
      vx cv cmul co caddc co cmpt wph cc0 c1 cabs cmin ccom cbl cfv co cA vx
      cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx cv cmul co caddc co cmpt wf vj
      cv cc0 c1 cabs cmin ccom cbl cfv co wcel wph cc0 c1 cabs cmin ccom cbl
      cfv co cD cA vx cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx cv cmul co
      caddc co cmpt wph cc0 c1 cabs cmin ccom cbl cfv co cZ cR cabs cmin ccom
      cbl cfv co cD vx cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx cv cmul co
      caddc co cmpt wph vx cR cZ wph cA cc cZ wph cA rmaneb.1 rmanopss
      rmaneb.5 sseldd rmaneb.2 rmaneaf rmaneb.4 fssd rmaneb.3 fssd adantr wph
      vj cv cc0 c1 cabs cmin ccom cbl cfv co wcel simpr fvco3d wph vj cv cc0
      c1 cabs cmin ccom cbl cfv co wcel wa cA cT cF cG vj cv vx cc0 c1 cabs
      cmin ccom cbl cfv co cZ cR vx cv cmul co caddc co cmpt cfv vr va wph cF
      cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin
      ccom cbl cfv co cA cmap co crab wcel vj cv cc0 c1 cabs cmin ccom cbl cfv
      co wcel rmaneb.6 adantr wph cG cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co
      cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab wcel vj
      cv cc0 c1 cabs cmin ccom cbl cfv co wcel rmaneb.7 adantr wph cT crp wcel
      vj cv cc0 c1 cabs cmin ccom cbl cfv co wcel rmaneb.8 adantr wph cc0 c1
      cabs cmin ccom cbl cfv co cA vj cv vx cc0 c1 cabs cmin ccom cbl cfv co
      cZ cR vx cv cmul co caddc co cmpt wph cc0 c1 cabs cmin ccom cbl cfv co
      cD cA vx cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx cv cmul co caddc co
      cmpt wph cc0 c1 cabs cmin ccom cbl cfv co cZ cR cabs cmin ccom cbl cfv
      co cD vx cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx cv cmul co caddc co
      cmpt wph vx cR cZ wph cA cc cZ wph cA rmaneb.1 rmanopss rmaneb.5 sseldd
      rmaneb.2 rmaneaf rmaneb.4 fssd rmaneb.3 fssd ffvelcdmda rmaneval eqtrd
      wph vj cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa cT vj cv vx cc0 c1
      cabs cmin ccom cbl cfv co cZ cR vx cv cmul co caddc co cmpt cfv cF cfv
      vj cv vx cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx cv cmul co caddc co
      cmpt cfv cG cfv cmin co wph vj cv cc0 c1 cabs cmin ccom cbl cfv co wcel
      wa vj cv vx cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx cv cmul co caddc
      co cmpt cfv cF cfv vj cv vx cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx cv
      cmul co caddc co cmpt cfv cG cfv wph vj cv cc0 c1 cabs cmin ccom cbl cfv
      co wcel wa cA cc vj cv vx cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx cv
      cmul co caddc co cmpt cfv cF wph vj cv cc0 c1 cabs cmin ccom cbl cfv co
      wcel wa cA cc0 c1 cabs cmin ccom cbl cfv co cc cF wph vj cv cc0 c1 cabs
      cmin ccom cbl cfv co wcel wa cA cc0 c1 cabs cmin ccom cbl cfv co cF wph
      vj cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa cF cc0 c1 cabs cmin ccom
      cbl cfv co cA cmap co wcel cc0 cF cfv cc0 wceq cA cc cF cdv co cdm wss
      wa wph vj cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa cF cc0 vr cv cfv
      cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv
      co cA cmap co crab wcel cF cc0 c1 cabs cmin ccom cbl cfv co cA cmap co
      wcel cc0 cF cfv cc0 wceq cA cc cF cdv co cdm wss wa wa wph cF cc0 vr cv
      cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl
      cfv co cA cmap co crab wcel vj cv cc0 c1 cabs cmin ccom cbl cfv co wcel
      rmaneb.6 adantr cA cF vr rmexnormel sylib simpld elmaprd cc0 c1 cabs
      cmin ccom cbl cfv co cc wss wph vj cv cc0 c1 cabs cmin ccom cbl cfv co
      wcel wa rmdkbss a1i fssd wph cc0 c1 cabs cmin ccom cbl cfv co cA vj cv
      vx cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx cv cmul co caddc co cmpt
      wph cc0 c1 cabs cmin ccom cbl cfv co cD cA vx cc0 c1 cabs cmin ccom cbl
      cfv co cZ cR vx cv cmul co caddc co cmpt wph cc0 c1 cabs cmin ccom cbl
      cfv co cZ cR cabs cmin ccom cbl cfv co cD vx cc0 c1 cabs cmin ccom cbl
      cfv co cZ cR vx cv cmul co caddc co cmpt wph vx cR cZ wph cA cc cZ wph
      cA rmaneb.1 rmanopss rmaneb.5 sseldd rmaneb.2 rmaneaf rmaneb.4 fssd
      rmaneb.3 fssd ffvelcdmda ffvelcdmd wph vj cv cc0 c1 cabs cmin ccom cbl
      cfv co wcel wa cA cc vj cv vx cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx
      cv cmul co caddc co cmpt cfv cG wph vj cv cc0 c1 cabs cmin ccom cbl cfv
      co wcel wa cA cc0 c1 cabs cmin ccom cbl cfv co cc cG wph vj cv cc0 c1
      cabs cmin ccom cbl cfv co wcel wa cA cc0 c1 cabs cmin ccom cbl cfv co cG
      wph vj cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa cG cc0 c1 cabs cmin
      ccom cbl cfv co cA cmap co wcel cc0 cG cfv cc0 wceq cA cc cG cdv co cdm
      wss wa wph vj cv cc0 c1 cabs cmin ccom cbl cfv co wcel wa cG cc0 vr cv
      cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl
      cfv co cA cmap co crab wcel cG cc0 c1 cabs cmin ccom cbl cfv co cA cmap
      co wcel cc0 cG cfv cc0 wceq cA cc cG cdv co cdm wss wa wa wph cG cc0 vr
      cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom
      cbl cfv co cA cmap co crab wcel vj cv cc0 c1 cabs cmin ccom cbl cfv co
      wcel rmaneb.7 adantr cA cG vr rmexnormel sylib simpld elmaprd cc0 c1
      cabs cmin ccom cbl cfv co cc wss wph vj cv cc0 c1 cabs cmin ccom cbl cfv
      co wcel wa rmdkbss a1i fssd wph cc0 c1 cabs cmin ccom cbl cfv co cA vj
      cv vx cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx cv cmul co caddc co cmpt
      wph cc0 c1 cabs cmin ccom cbl cfv co cD cA vx cc0 c1 cabs cmin ccom cbl
      cfv co cZ cR vx cv cmul co caddc co cmpt wph cc0 c1 cabs cmin ccom cbl
      cfv co cZ cR cabs cmin ccom cbl cfv co cD vx cc0 c1 cabs cmin ccom cbl
      cfv co cZ cR vx cv cmul co caddc co cmpt wph vx cR cZ wph cA cc cZ wph
      cA rmaneb.1 rmanopss rmaneb.5 sseldd rmaneb.2 rmaneaf rmaneb.4 fssd
      rmaneb.3 fssd ffvelcdmda ffvelcdmd subcld wph cT crp wcel vj cv cc0 c1
      cabs cmin ccom cbl cfv co wcel rmaneb.8 adantr wph vj cv cc0 c1 cabs
      cmin ccom cbl cfv co wcel wa vy cv cF cfv vy cv cG cfv cmin co cabs cfv
      cT clt wbr vj cv vx cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx cv cmul co
      caddc co cmpt cfv cF cfv vj cv vx cc0 c1 cabs cmin ccom cbl cfv co cZ cR
      vx cv cmul co caddc co cmpt cfv cG cfv cmin co cabs cfv cT clt wbr vy cD
      vj cv vx cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx cv cmul co caddc co
      cmpt cfv vy cv vj cv vx cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx cv
      cmul co caddc co cmpt cfv wceq vy cv cF cfv vy cv cG cfv cmin co cabs
      cfv vj cv vx cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx cv cmul co caddc
      co cmpt cfv cF cfv vj cv vx cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx cv
      cmul co caddc co cmpt cfv cG cfv cmin co cabs cfv cT clt vy cv vj cv vx
      cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx cv cmul co caddc co cmpt cfv
      wceq vy cv cF cfv vy cv cG cfv cmin co vj cv vx cc0 c1 cabs cmin ccom
      cbl cfv co cZ cR vx cv cmul co caddc co cmpt cfv cF cfv vj cv vx cc0 c1
      cabs cmin ccom cbl cfv co cZ cR vx cv cmul co caddc co cmpt cfv cG cfv
      cmin co cabs vy cv vj cv vx cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx cv
      cmul co caddc co cmpt cfv wceq vy cv cF cfv vj cv vx cc0 c1 cabs cmin
      ccom cbl cfv co cZ cR vx cv cmul co caddc co cmpt cfv cF cfv vy cv cG
      cfv vj cv vx cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx cv cmul co caddc
      co cmpt cfv cG cfv cmin vy cv vj cv vx cc0 c1 cabs cmin ccom cbl cfv co
      cZ cR vx cv cmul co caddc co cmpt cfv cF fveq2 vy cv vj cv vx cc0 c1
      cabs cmin ccom cbl cfv co cZ cR vx cv cmul co caddc co cmpt cfv cG fveq2
      oveq12d fveq2d breq1d wph vy cv cF cfv vy cv cG cfv cmin co cabs cfv cT
      clt wbr vy cD wral vj cv cc0 c1 cabs cmin ccom cbl cfv co wcel rmaneb.9
      adantr wph cc0 c1 cabs cmin ccom cbl cfv co cD vj cv vx cc0 c1 cabs cmin
      ccom cbl cfv co cZ cR vx cv cmul co caddc co cmpt wph cc0 c1 cabs cmin
      ccom cbl cfv co cZ cR cabs cmin ccom cbl cfv co cD vx cc0 c1 cabs cmin
      ccom cbl cfv co cZ cR vx cv cmul co caddc co cmpt wph vx cR cZ wph cA cc
      cZ wph cA rmaneb.1 rmanopss rmaneb.5 sseldd rmaneb.2 rmaneaf rmaneb.4
      fssd ffvelcdmda rspcdva rmanesu eqeltrd ralrimiva vj cc0 c1 cabs cmin
      ccom cbl cfv co cc0 c1 cabs cmin ccom cbl cfv co va cA c1 cT cdiv co va
      cv cF cfv va cv cG cfv cmin co cmul co cmpt vx cc0 c1 cabs cmin ccom cbl
      cfv co cZ cR vx cv cmul co caddc co cmpt ccom ffnfv sylanbrc $.
  $( Holomorphicity of the pulled-back difference. $)
  rmanebh $p |- ( ph -> ( 0 ( ball ` ( abs o. - ) ) 1 ) C_ dom ( CC _D ( ( a
    e. A |-> ( ( 1 / T ) x. ( ( F ` a ) - ( G ` a ) ) ) ) o. ( x e. ( 0 ( ball
    ` ( abs o. - ) ) 1 ) |-> ( Z + ( R x. x ) ) ) ) ) ) $=
    wph cc0 c1 cabs cmin ccom cbl cfv co cA cc vx cc0 c1 cabs cmin ccom cbl
      cfv co cZ cR vx cv cmul co caddc co cmpt va cA c1 cT cdiv co va cv cF
      cfv va cv cG cfv cmin co cmul co cmpt wph cc0 c1 cabs cmin ccom cbl cfv
      co cD cA vx cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx cv cmul co caddc
      co cmpt wph cc0 c1 cabs cmin ccom cbl cfv co cZ cR cabs cmin ccom cbl
      cfv co cD vx cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx cv cmul co caddc
      co cmpt wph vx cR cZ wph cA cc cZ wph cA rmaneb.1 rmanopss rmaneb.5
      sseldd rmaneb.2 rmaneaf rmaneb.4 fssd rmaneb.3 fssd wph cA cT cF cG vr
      va rmaneb.6 rmaneb.7 rmaneb.8 rmanef wph vx cR cZ wph cA cc cZ wph cA
      rmaneb.1 rmanopss rmaneb.5 sseldd rmaneb.2 rmaneah wph cA cT cF cG vr va
      rmaneb.6 rmaneb.7 rmaneb.8 rmanehol rmancomp $.
  $( Exact derivative of this self-map at zero. $)
  rmanebd $p |- ( ph -> ( ( CC _D ( ( a e. A |-> ( ( 1 / T ) x. ( ( F ` a ) -
    ( G ` a ) ) ) ) o. ( x e. ( 0 ( ball ` ( abs o. - ) ) 1 ) |-> ( Z + ( R x.
    x ) ) ) ) ) ` 0 ) = ( ( ( 1 / T ) x. ( ( ( CC _D F ) ` Z ) - ( ( CC _D G )
    ` Z ) ) ) x. R ) ) $=
    wph cc0 cc va cA c1 cT cdiv co va cv cF cfv va cv cG cfv cmin co cmul co
      cmpt vx cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx cv cmul co caddc co
      cmpt ccom cdv co cfv cc0 vx cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx cv
      cmul co caddc co cmpt cfv cc va cA c1 cT cdiv co va cv cF cfv va cv cG
      cfv cmin co cmul co cmpt cdv co cfv cc0 cc vx cc0 c1 cabs cmin ccom cbl
      cfv co cZ cR vx cv cmul co caddc co cmpt cdv co cfv cmul co c1 cT cdiv
      co cZ cc cF cdv co cfv cZ cc cG cdv co cfv cmin co cmul co cR cmul co
      wph cc0 cc cc va cA c1 cT cdiv co va cv cF cfv va cv cG cfv cmin co cmul
      co cmpt vx cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx cv cmul co caddc co
      cmpt cA cc0 c1 cabs cmin ccom cbl cfv co wph cA cT cF cG vr va rmaneb.6
      rmaneb.7 rmaneb.8 rmanef wph cA rmaneb.1 rmanopss wph cc0 c1 cabs cmin
      ccom cbl cfv co cD cA vx cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx cv
      cmul co caddc co cmpt wph cc0 c1 cabs cmin ccom cbl cfv co cZ cR cabs
      cmin ccom cbl cfv co cD vx cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx cv
      cmul co caddc co cmpt wph vx cR cZ wph cA cc cZ wph cA rmaneb.1 rmanopss
      rmaneb.5 sseldd rmaneb.2 rmaneaf rmaneb.4 fssd rmaneb.3 fssd cc0 c1 cabs
      cmin ccom cbl cfv co cc wss wph rmdkbss a1i cc cr cc cpr wcel wph
      cnelprrecn a1i cc cr cc cpr wcel wph cnelprrecn a1i wph cA cc va cA c1
      cT cdiv co va cv cF cfv va cv cG cfv cmin co cmul co cmpt cdv co cdm cc0
      vx cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx cv cmul co caddc co cmpt
      cfv wph cA cT cF cG vr va rmaneb.6 rmaneb.7 rmaneb.8 rmanehol wph cc0 vx
      cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx cv cmul co caddc co cmpt cfv
      cZ cA wph vx cR cZ wph cA cc cZ wph cA rmaneb.1 rmanopss rmaneb.5 sseldd
      rmaneb.2 rmaneaz rmaneb.5 eqeltrd sseldd wph cc0 c1 cabs cmin ccom cbl
      cfv co cc vx cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx cv cmul co caddc
      co cmpt cdv co cdm cc0 wph vx cR cZ wph cA cc cZ wph cA rmaneb.1
      rmanopss rmaneb.5 sseldd rmaneb.2 rmaneah cc0 cc0 c1 cabs cmin ccom cbl
      cfv co wcel wph rmdkb0 a1i sseldd dvco wph cc0 vx cc0 c1 cabs cmin ccom
      cbl cfv co cZ cR vx cv cmul co caddc co cmpt cfv cc va cA c1 cT cdiv co
      va cv cF cfv va cv cG cfv cmin co cmul co cmpt cdv co cfv c1 cT cdiv co
      cZ cc cF cdv co cfv cZ cc cG cdv co cfv cmin co cmul co cc0 cc vx cc0 c1
      cabs cmin ccom cbl cfv co cZ cR vx cv cmul co caddc co cmpt cdv co cfv
      cR cmul wph cc0 vx cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx cv cmul co
      caddc co cmpt cfv cc va cA c1 cT cdiv co va cv cF cfv va cv cG cfv cmin
      co cmul co cmpt cdv co cfv cZ cc va cA c1 cT cdiv co va cv cF cfv va cv
      cG cfv cmin co cmul co cmpt cdv co cfv c1 cT cdiv co cZ cc cF cdv co cfv
      cZ cc cG cdv co cfv cmin co cmul co wph cc0 vx cc0 c1 cabs cmin ccom cbl
      cfv co cZ cR vx cv cmul co caddc co cmpt cfv cZ cc va cA c1 cT cdiv co
      va cv cF cfv va cv cG cfv cmin co cmul co cmpt cdv co wph vx cR cZ wph
      cA cc cZ wph cA rmaneb.1 rmanopss rmaneb.5 sseldd rmaneb.2 rmaneaz
      fveq2d wph cA cT cF cG cZ vr va rmaneb.6 rmaneb.7 rmaneb.8 rmaneb.5
      rmanedval eqtrd wph vx cR cZ wph cA cc cZ wph cA rmaneb.1 rmanopss
      rmaneb.5 sseldd rmaneb.2 rmanead oveq12d eqtrd $.
$}

${
  $d x a r y j $.
  $d x A $.
  $d x D $.
  $d x F $.
  $d x G $.
  $d x T $.
  $d x R $.
  $d x Z $.
  $d a A $.
  $d a D $.
  $d a F $.
  $d a G $.
  $d a T $.
  $d a R $.
  $d a Z $.
  $d r A $.
  $d r D $.
  $d r F $.
  $d r G $.
  $d r T $.
  $d r R $.
  $d r Z $.
  $d y A $.
  $d y D $.
  $d y F $.
  $d y G $.
  $d y T $.
  $d y R $.
  $d y Z $.
  $d j A $.
  $d j D $.
  $d j F $.
  $d j G $.
  $d j T $.
  $d j R $.
  $d j Z $.
  $d x ph $.
  $d a ph $.
  $d j ph $.
  $d h x $.
  $d h a $.
  $d h A $.
  $d h F $.
  $d h G $.
  $d h T $.
  $d h R $.
  $d h Z $.
  rmaneb8.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmaneb8.2 $e |- ( ph -> R e. RR+ ) $.
  rmaneb8.3 $e |- ( ph -> D C_ A ) $.
  rmaneb8.4 $e |- ( ph -> ( Z ( ball ` ( abs o. - ) ) R ) C_ D ) $.
  rmaneb8.5 $e |- ( ph -> Z e. A ) $.
  rmaneb8.6 $e |- ( ph -> F e. { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m A )
    | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } ) $.
  rmaneb8.7 $e |- ( ph -> G e. { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m A )
    | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } ) $.
  rmaneb8.8 $e |- ( ph -> T e. RR+ ) $.
  rmaneb8.9 $e |- ( ph -> A. y e. D ( abs ` ( ( F ` y ) - ( G ` y ) ) ) < T )
    $.
  rmaneb8.u $e |- ( ph -> A. h e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m ( 0 (
    ball ` ( abs o. - ) ) 1 ) ) ( ( 0 ( ball ` ( abs o. - ) ) 1 ) C_ dom ( CC
    _D h ) -> ( abs ` ( ( CC _D h ) ` 0 ) ) <_ 8 ) ) $.
  $( An origin derivative estimate for holomorphic disk self-maps yields the
    required difference estimate at the chosen center. $)
  rmaneb8 $p |- ( ph -> ( abs ` ( ( ( CC _D F ) ` Z ) - ( ( CC _D G ) ` Z ) )
    ) < ( ( 9 / R ) x. T ) ) $=
    wph cR cT cZ cc cF cdv co cfv cZ cc cG cdv co cfv cmin co wph cZ cc cF cdv
      co cfv cZ cc cG cdv co cfv wph cA cc cZ cc cF cdv co wph cA cF vr
      rmaneb8.6 rmanedc rmaneb8.5 ffvelcdmd wph cA cc cZ cc cG cdv co wph cA
      cG vr rmaneb8.7 rmanedc rmaneb8.5 ffvelcdmd subcld rmaneb8.8 rmaneb8.2
      wph cc0 cc va cA c1 cT cdiv co va cv cF cfv va cv cG cfv cmin co cmul co
      cmpt vx cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx cv cmul co caddc co
      cmpt ccom cdv co cfv cabs cfv c1 cT cdiv co cZ cc cF cdv co cfv cZ cc cG
      cdv co cfv cmin co cmul co cR cmul co cabs cfv c8 cle wph cc0 cc va cA
      c1 cT cdiv co va cv cF cfv va cv cG cfv cmin co cmul co cmpt vx cc0 c1
      cabs cmin ccom cbl cfv co cZ cR vx cv cmul co caddc co cmpt ccom cdv co
      cfv c1 cT cdiv co cZ cc cF cdv co cfv cZ cc cG cdv co cfv cmin co cmul
      co cR cmul co cabs wph vx vy cA cD cR cT cF cG cZ vr va rmaneb8.1
      rmaneb8.2 rmaneb8.3 rmaneb8.4 rmaneb8.5 rmaneb8.6 rmaneb8.7 rmaneb8.8
      rmaneb8.9 rmanebd fveq2d wph vh va cA c1 cT cdiv co va cv cF cfv va cv
      cG cfv cmin co cmul co cmpt vx cc0 c1 cabs cmin ccom cbl cfv co cZ cR vx
      cv cmul co caddc co cmpt ccom rmaneb8.u wph vx vy cA cD cR cT cF cG cZ
      vr va rmaneb8.1 rmaneb8.2 rmaneb8.3 rmaneb8.4 rmaneb8.5 rmaneb8.6
      rmaneb8.7 rmaneb8.8 rmaneb8.9 rmanebf wph vx vy cA cD cR cT cF cG cZ vr
      va rmaneb8.1 rmaneb8.2 rmaneb8.3 rmaneb8.4 rmaneb8.5 rmaneb8.6 rmaneb8.7
      rmaneb8.8 rmaneb8.9 rmanebh rmane8 eqbrtrrd rmanesbd $.
$}

${
  rmanhsame.1 $e |- ( ph -> X e. CC ) $.
  rmanhsame.2 $e |- ( ph -> Y e. CC ) $.
  rmanhsame.3 $e |- ( ph -> ( X ^ 2 ) = ( Y ^ 2 ) ) $.
  rmanhsame.4 $e |- ( ph -> ( X + Y ) =/= 0 ) $.
  $( Two complex square roots agree when their sum is nonzero. $)
  rmanhsame $p |- ( ph -> X = Y ) $=
    wph cX cY wceq cX cY cneg wceq wph cX c2 cexp co cY c2 cexp co wceq cX cY
      wceq cX cY cneg wceq wo rmanhsame.3 wph cX cc wcel cY cc wcel cX c2 cexp
      co cY c2 cexp co wceq cX cY wceq cX cY cneg wceq wo wb rmanhsame.1
      rmanhsame.2 cX cY sqeqor syl2anc mpbid wph cX cY caddc co cc0 wceq cX cY
      cneg wceq wph cX cY caddc co cc0 rmanhsame.4 neneqd wph cX cc wcel cY cc
      wcel cX cY caddc co cc0 wceq cX cY cneg wceq wb rmanhsame.1 rmanhsame.2
      cX cY addeq0 syl2anc mtbid olcnd $.
$}

${
  $d x ph $.
  $d x A $.
  $d x H $.
  $d x P $.
  rmanhr.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmanhr.2 $e |- ( ph -> P e. CC ) $.
  rmanhr.3 $e |- ( ph -> -. P e. A ) $.
  rmanhr.4 $e |- ( ph -> H : A --> CC ) $.
  rmanhr.5 $e |- ( ph -> A C_ dom ( CC _D H ) ) $.
  rmanhr.6 $e |- ( ( ph /\ x e. A ) -> ( ( H ` x ) ^ 2 ) = ( x - P ) ) $.
  $( The shifted square polynomial recovers each source point from the chosen
    root. $)
  rmanhr $p |- ( ( ph /\ x e. A ) -> ( P + ( ( H ` x ) ^ 2 ) ) = x ) $=
    wph vx cv cA wcel wa cP vx cv cH cfv c2 cexp co caddc co cP vx cv cP cmin
      co caddc co vx cv wph vx cv cA wcel wa vx cv cH cfv c2 cexp co vx cv cP
      cmin co cP caddc rmanhr.6 oveq2d wph vx cv cA wcel wa cP vx cv wph cP cc
      wcel vx cv cA wcel rmanhr.2 adantr wph cA cc vx cv wph cA rmanhr.1
      rmanopss sselda pncan3d eqtrd $.
  $( The chosen square root has no zeros, since the exterior point is omitted.
    $)
  rmanhrnz $p |- ( ( ph /\ x e. A ) -> ( H ` x ) =/= 0 ) $=
    wph vx cv cA wcel wa vx cv cH cfv c2 cexp co cc0 wne vx cv cH cfv cc0 wne
      wph vx cv cA wcel wa vx cv cH cfv c2 cexp co vx cv cP cmin co cc0
      rmanhr.6 wph vx cv cA wcel wa vx cv cP wph cA cc vx cv wph cA rmanhr.1
      rmanopss sselda wph cP cc wcel vx cv cA wcel rmanhr.2 adantr wph vx cv
      cA wcel wa vx cv cA wcel cP cA wcel wn vx cv cP wne wph vx cv cA wcel
      simpr wph cP cA wcel wn vx cv cA wcel rmanhr.3 adantr vx cv cP cA nelne2
      syl2anc subne0d eqnetrd wph vx cv cA wcel wa vx cv cH cfv cc wcel vx cv
      cH cfv c2 cexp co cc0 wne vx cv cH cfv cc0 wne wb wph cA cc vx cv cH
      rmanhr.4 ffvelcdmda vx cv cH cfv sqne0 syl mpbid $.
  $( The selector is nonzero at every point of the chosen range. $)
  rmanhrtest $p |- ( ( ph /\ x e. A ) -> ( ( H ` ( P + ( ( H ` x ) ^ 2 ) ) ) +
    ( H ` x ) ) =/= 0 ) $=
    wph vx cv cA wcel wa cP vx cv cH cfv c2 cexp co caddc co cH cfv vx cv cH
      cfv caddc co vx cv cH cfv vx cv cH cfv caddc co cc0 wph vx cv cA wcel wa
      cP vx cv cH cfv c2 cexp co caddc co cH cfv vx cv cH cfv vx cv cH cfv
      caddc wph vx cv cA wcel wa cP vx cv cH cfv c2 cexp co caddc co vx cv cH
      wph vx cA cP cH rmanhr.1 rmanhr.2 rmanhr.3 rmanhr.4 rmanhr.5 rmanhr.6
      rmanhr fveq2d oveq1d wph vx cv cA wcel wa vx cv cH cfv c2 cmul co vx cv
      cH cfv vx cv cH cfv caddc co cc0 wph vx cv cA wcel wa vx cv cH cfv wph
      cA cc vx cv cH rmanhr.4 ffvelcdmda times2d wph vx cv cA wcel wa vx cv cH
      cfv c2 wph cA cc vx cv cH rmanhr.4 ffvelcdmda wph vx cv cA wcel wa 2cnd
      wph vx cA cP cH rmanhr.1 rmanhr.2 rmanhr.3 rmanhr.4 rmanhr.5 rmanhr.6
      rmanhrnz c2 cc0 wne wph vx cv cA wcel wa 2ne0 a1i mulne0d eqnetrrd
      eqnetrd $.
  $( At every point of the reflected range the same selector vanishes. $)
  rmanhrneg $p |- ( ( ph /\ x e. A ) -> ( ( H ` ( P + ( -u ( H ` x ) ^ 2 ) ) )
    + -u ( H ` x ) ) = 0 ) $=
    wph vx cv cA wcel wa cP vx cv cH cfv cneg c2 cexp co caddc co cH cfv vx cv
      cH cfv cneg caddc co vx cv cH cfv vx cv cH cfv cneg caddc co vx cv cH
      cfv vx cv cH cfv cmin co cc0 wph vx cv cA wcel wa cP vx cv cH cfv cneg
      c2 cexp co caddc co cH cfv vx cv cH cfv vx cv cH cfv cneg caddc wph vx
      cv cA wcel wa cP vx cv cH cfv cneg c2 cexp co caddc co vx cv cH wph vx
      cv cA wcel wa cP vx cv cH cfv cneg c2 cexp co caddc co cP vx cv cH cfv
      c2 cexp co caddc co vx cv wph vx cv cA wcel wa vx cv cH cfv cneg c2 cexp
      co vx cv cH cfv c2 cexp co cP caddc wph vx cv cA wcel wa vx cv cH cfv
      wph cA cc vx cv cH rmanhr.4 ffvelcdmda sqnegd oveq2d wph vx cA cP cH
      rmanhr.1 rmanhr.2 rmanhr.3 rmanhr.4 rmanhr.5 rmanhr.6 rmanhr eqtrd
      fveq2d oveq1d wph vx cv cA wcel wa vx cv cH cfv vx cv cH cfv wph cA cc
      vx cv cH rmanhr.4 ffvelcdmda wph cA cc vx cv cH rmanhr.4 ffvelcdmda
      negsubd wph vx cv cA wcel wa vx cv cH cfv wph cA cc vx cv cH rmanhr.4
      ffvelcdmda subidd 3eqtrd $.
$}

${
  $d x ph $.
  $d x A $.
  $d x H $.
  $d x P $.
  $d u x $.
  $d u P $.
  $d u H $.
  $d u S $.
  $d x S $.
  rmanhleft.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmanhleft.2 $e |- ( ph -> P e. CC ) $.
  rmanhleft.3 $e |- ( ph -> -. P e. A ) $.
  rmanhleft.4 $e |- ( ph -> H : A --> CC ) $.
  rmanhleft.5 $e |- ( ph -> A C_ dom ( CC _D H ) ) $.
  rmanhleft.6 $e |- ( ( ph /\ x e. A ) -> ( ( H ` x ) ^ 2 ) = ( x - P ) ) $.
  rmanhleft.s $e |- ( ph -> ran H C_ S ) $.
  $( On every set containing the range, the shifted square polynomial is a
    left inverse. $)
  rmanhleft $p |- ( ph -> ( ( u e. S |-> ( P + ( u ^ 2 ) ) ) o. H ) = ( _I |`
    A ) ) $=
    wph vu cS cP vu cv c2 cexp co caddc co cmpt cH ccom vx cA vx cv cmpt cid
      cA cres wph vu cS cP vu cv c2 cexp co caddc co cmpt cH ccom vx cA cP vx
      cv cH cfv c2 cexp co caddc co cmpt vx cA vx cv cmpt wph vx vu cA cS vx
      cv cH cfv cP vu cv c2 cexp co caddc co cP vx cv cH cfv c2 cexp co caddc
      co cH vu cS cP vu cv c2 cexp co caddc co cmpt wph vx cv cA wcel wa cH
      crn cS vx cv cH cfv wph cH crn cS wss vx cv cA wcel rmanhleft.s adantr
      wph vx cv cA wcel wa cA vx cv cH wph cH cA wfn vx cv cA wcel wph cA cc
      cH rmanhleft.4 ffnd adantr wph vx cv cA wcel simpr fnfvelrnd sseldd wph
      vx cA cc cH rmanhleft.4 feqmptd wph vu cS cP vu cv c2 cexp co caddc co
      cmpt eqidd vu cv vx cv cH cfv wceq vu cv c2 cexp co vx cv cH cfv c2 cexp
      co cP caddc vu cv vx cv cH cfv c2 cexp oveq1 oveq2d fmptco wph vx cA cP
      vx cv cH cfv c2 cexp co caddc co vx cv wph vx cA cP cH rmanhleft.1
      rmanhleft.2 rmanhleft.3 rmanhleft.4 rmanhleft.5 rmanhleft.6 rmanhr
      mpteq2dva eqtrd vx cA mptresid eqtr4di $.
$}

${
  $d x ph $.
  $d x A $.
  $d x H $.
  $d x P $.
  $d u x $.
  $d u P $.
  $d u H $.
  rmanhinj.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmanhinj.2 $e |- ( ph -> P e. CC ) $.
  rmanhinj.3 $e |- ( ph -> -. P e. A ) $.
  rmanhinj.4 $e |- ( ph -> H : A --> CC ) $.
  rmanhinj.5 $e |- ( ph -> A C_ dom ( CC _D H ) ) $.
  rmanhinj.6 $e |- ( ( ph /\ x e. A ) -> ( ( H ` x ) ^ 2 ) = ( x - P ) ) $.
  $( Every branch of the shifted square root is injective. $)
  rmanhinj $p |- ( ph -> H : A -1-1-> CC ) $=
    wph cA cc cH wf vu cc cP vu cv c2 cexp co caddc co cmpt cH ccom cid cA
      cres wceq cA cc cH wf1 rmanhinj.4 wph vx vu cA cP cc cH rmanhinj.1
      rmanhinj.2 rmanhinj.3 rmanhinj.4 rmanhinj.5 rmanhinj.6 wph cA cc cH
      rmanhinj.4 frnd rmanhleft cA cc vu cc cP vu cv c2 cexp co caddc co cmpt
      cH fcof1 syl2anc $.
$}

${
  $d x ph $.
  $d x A $.
  $d x H $.
  $d x P $.
  $d u y $.
  $d u ph $.
  $d u A $.
  $d u P $.
  $d u H $.
  $d y A $.
  $d y P $.
  $d y H $.
  $d y ph $.
  $d x u $.
  $d x y $.
  rmanhrin.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmanhrin.2 $e |- ( ph -> P e. CC ) $.
  rmanhrin.3 $e |- ( ph -> -. P e. A ) $.
  rmanhrin.4 $e |- ( ph -> H : A --> CC ) $.
  rmanhrin.5 $e |- ( ph -> A C_ dom ( CC _D H ) ) $.
  rmanhrin.6 $e |- ( ( ph /\ x e. A ) -> ( ( H ` x ) ^ 2 ) = ( x - P ) ) $.
  $( The range of the root lies in the selected open set. $)
  rmanhrin $p |- ( ph -> ran H C_ ( `' ( y e. ( `' ( u e. CC |-> ( P + ( u ^ 2
    ) ) ) " A ) |-> ( ( H ` ( P + ( y ^ 2 ) ) ) + y ) ) " ( CC \ { 0 } ) ) )
    $=
    wph cA vy vu cc cP vu cv c2 cexp co caddc co cmpt ccnv cA cima cP vy cv c2
      cexp co caddc co cH cfv vy cv caddc co cmpt ccnv cc cc0 csn cdif cima cH
      wph cH cA wfn vx cv cH cfv vy vu cc cP vu cv c2 cexp co caddc co cmpt
      ccnv cA cima cP vy cv c2 cexp co caddc co cH cfv vy cv caddc co cmpt
      ccnv cc cc0 csn cdif cima wcel vx cA wral wa cA vy vu cc cP vu cv c2
      cexp co caddc co cmpt ccnv cA cima cP vy cv c2 cexp co caddc co cH cfv
      vy cv caddc co cmpt ccnv cc cc0 csn cdif cima cH wf wph cH cA wfn vx cv
      cH cfv vy vu cc cP vu cv c2 cexp co caddc co cmpt ccnv cA cima cP vy cv
      c2 cexp co caddc co cH cfv vy cv caddc co cmpt ccnv cc cc0 csn cdif cima
      wcel vx cA wral wph cA cc cH rmanhrin.4 ffnd wph vx cv cH cfv vy vu cc
      cP vu cv c2 cexp co caddc co cmpt ccnv cA cima cP vy cv c2 cexp co caddc
      co cH cfv vy cv caddc co cmpt ccnv cc cc0 csn cdif cima wcel vx cA wph
      vx cv cA wcel wa vy vu cA cP cH vx cv cH cfv wph cA ccnfld ctopn cfv
      wcel vx cv cA wcel rmanhrin.1 adantr wph cP cc wcel vx cv cA wcel
      rmanhrin.2 adantr wph cH cA cc ccncf co wcel vx cv cA wcel wph cA cc cH
      rmanhrin.4 rmanhrin.5 rmancn adantr wph vx cv cA wcel wa vu cA cP vx cv
      cH cfv wph cP cc wcel vx cv cA wcel rmanhrin.2 adantr wph cA cc vx cv cH
      rmanhrin.4 ffvelcdmda wph vx cv cA wcel wa cP vx cv cH cfv c2 cexp co
      caddc co vx cv cA wph vx cA cP cH rmanhrin.1 rmanhrin.2 rmanhrin.3
      rmanhrin.4 rmanhrin.5 rmanhrin.6 rmanhr wph vx cv cA wcel simpr eqeltrd
      rmanpin wph vx cA cP cH rmanhrin.1 rmanhrin.2 rmanhrin.3 rmanhrin.4
      rmanhrin.5 rmanhrin.6 rmanhrtest rmanhsin ralrimiva jca vx cA vy vu cc
      cP vu cv c2 cexp co caddc co cmpt ccnv cA cima cP vy cv c2 cexp co caddc
      co cH cfv vy cv caddc co cmpt ccnv cc cc0 csn cdif cima cH ffnfv sylibr
      frnd $.
  $( The reflected range and the range of the root are disjoint. $)
  rmanhmiss $p |- ( ( ph /\ x e. A ) -> -. -u ( H ` x ) e. ran H ) $=
    wph vx cv cA wcel wa vx cv cH cfv cneg cH crn wcel vx cv cH cfv cneg vy vu
      cc cP vu cv c2 cexp co caddc co cmpt ccnv cA cima cP vy cv c2 cexp co
      caddc co cH cfv vy cv caddc co cmpt ccnv cc cc0 csn cdif cima wcel wph
      vx cv cA wcel wa vx cv cH cfv cneg vy vu cc cP vu cv c2 cexp co caddc co
      cmpt ccnv cA cima cP vy cv c2 cexp co caddc co cH cfv vy cv caddc co
      cmpt ccnv cc cc0 csn cdif cima wcel cP vx cv cH cfv cneg c2 cexp co
      caddc co cH cfv vx cv cH cfv cneg caddc co cc0 wceq wn wph vx cv cA wcel
      wa cP vx cv cH cfv cneg c2 cexp co caddc co cH cfv vx cv cH cfv cneg
      caddc co cc0 wceq wph vx cA cP cH rmanhrin.1 rmanhrin.2 rmanhrin.3
      rmanhrin.4 rmanhrin.5 rmanhrin.6 rmanhrneg notnotd wph vx cv cA wcel wa
      vx cv cH cfv cneg vy vu cc cP vu cv c2 cexp co caddc co cmpt ccnv cA
      cima cP vy cv c2 cexp co caddc co cH cfv vy cv caddc co cmpt ccnv cc cc0
      csn cdif cima wcel wa cP vx cv cH cfv cneg c2 cexp co caddc co cH cfv vx
      cv cH cfv cneg caddc co cc0 wph vx cv cA wcel wa vx cv cH cfv cneg vy vu
      cc cP vu cv c2 cexp co caddc co cmpt ccnv cA cima cP vy cv c2 cexp co
      caddc co cH cfv vy cv caddc co cmpt ccnv cc cc0 csn cdif cima wcel wa vy
      vu cA cP cH vx cv cH cfv cneg wph vx cv cA wcel wa cA ccnfld ctopn cfv
      wcel vx cv cH cfv cneg vy vu cc cP vu cv c2 cexp co caddc co cmpt ccnv
      cA cima cP vy cv c2 cexp co caddc co cH cfv vy cv caddc co cmpt ccnv cc
      cc0 csn cdif cima wcel wph cA ccnfld ctopn cfv wcel vx cv cA wcel
      rmanhrin.1 adantr adantr wph vx cv cA wcel wa cP cc wcel vx cv cH cfv
      cneg vy vu cc cP vu cv c2 cexp co caddc co cmpt ccnv cA cima cP vy cv c2
      cexp co caddc co cH cfv vy cv caddc co cmpt ccnv cc cc0 csn cdif cima
      wcel wph cP cc wcel vx cv cA wcel rmanhrin.2 adantr adantr wph vx cv cA
      wcel wa cH cA cc ccncf co wcel vx cv cH cfv cneg vy vu cc cP vu cv c2
      cexp co caddc co cmpt ccnv cA cima cP vy cv c2 cexp co caddc co cH cfv
      vy cv caddc co cmpt ccnv cc cc0 csn cdif cima wcel wph cH cA cc ccncf co
      wcel vx cv cA wcel wph cA cc cH rmanhrin.4 rmanhrin.5 rmancn adantr
      adantr wph vx cv cA wcel wa vx cv cH cfv cneg vy vu cc cP vu cv c2 cexp
      co caddc co cmpt ccnv cA cima cP vy cv c2 cexp co caddc co cH cfv vy cv
      caddc co cmpt ccnv cc cc0 csn cdif cima wcel simpr rmanhsne neneqd mtand
      wph vx cv cA wcel wa cH crn vy vu cc cP vu cv c2 cexp co caddc co cmpt
      ccnv cA cima cP vy cv c2 cexp co caddc co cH cfv vy cv caddc co cmpt
      ccnv cc cc0 csn cdif cima vx cv cH cfv cneg wph cH crn vy vu cc cP vu cv
      c2 cexp co caddc co cmpt ccnv cA cima cP vy cv c2 cexp co caddc co cH
      cfv vy cv caddc co cmpt ccnv cc cc0 csn cdif cima wss vx cv cA wcel wph
      vx vy vu cA cP cH rmanhrin.1 rmanhrin.2 rmanhrin.3 rmanhrin.4 rmanhrin.5
      rmanhrin.6 rmanhrin adantr sselda mtand $.
$}

${
  $d x ph $.
  $d x A $.
  $d x H $.
  $d x P $.
  $d u y $.
  $d u ph $.
  $d u A $.
  $d u P $.
  $d u H $.
  $d y A $.
  $d y P $.
  $d y H $.
  $d y ph $.
  $d x u $.
  $d x y $.
  $d v x $.
  $d v y $.
  $d v u $.
  $d v A $.
  $d v H $.
  $d v P $.
  $d v ph $.
  rmanhrange.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmanhrange.2 $e |- ( ph -> P e. CC ) $.
  rmanhrange.3 $e |- ( ph -> -. P e. A ) $.
  rmanhrange.4 $e |- ( ph -> H : A --> CC ) $.
  rmanhrange.5 $e |- ( ph -> A C_ dom ( CC _D H ) ) $.
  rmanhrange.6 $e |- ( ( ph /\ x e. A ) -> ( ( H ` x ) ^ 2 ) = ( x - P ) ) $.
  $( A nonzero shifted square-root branch has range equal to the nonvanishing
    locus of the selector on the full preimage. $)
  rmanhrange $p |- ( ph -> ran H = ( `' ( y e. ( `' ( u e. CC |-> ( P + ( u ^
    2 ) ) ) " A ) |-> ( ( H ` ( P + ( y ^ 2 ) ) ) + y ) ) " ( CC \ { 0 } ) ) )
    $=
    wph vv cH crn vy vu cc cP vu cv c2 cexp co caddc co cmpt ccnv cA cima cP
      vy cv c2 cexp co caddc co cH cfv vy cv caddc co cmpt ccnv cc cc0 csn
      cdif cima wph vx vy vu cA cP cH rmanhrange.1 rmanhrange.2 rmanhrange.3
      rmanhrange.4 rmanhrange.5 rmanhrange.6 rmanhrin wph vv cv vy vu cc cP vu
      cv c2 cexp co caddc co cmpt ccnv cA cima cP vy cv c2 cexp co caddc co cH
      cfv vy cv caddc co cmpt ccnv cc cc0 csn cdif cima wcel wa cP vv cv c2
      cexp co caddc co cH cfv vv cv cH crn wph vv cv vy vu cc cP vu cv c2 cexp
      co caddc co cmpt ccnv cA cima cP vy cv c2 cexp co caddc co cH cfv vy cv
      caddc co cmpt ccnv cc cc0 csn cdif cima wcel wa cP vv cv c2 cexp co
      caddc co cH cfv vv cv wph vv cv vy vu cc cP vu cv c2 cexp co caddc co
      cmpt ccnv cA cima cP vy cv c2 cexp co caddc co cH cfv vy cv caddc co
      cmpt ccnv cc cc0 csn cdif cima wcel wa cA cc cP vv cv c2 cexp co caddc
      co cH wph cA cc cH wf vv cv vy vu cc cP vu cv c2 cexp co caddc co cmpt
      ccnv cA cima cP vy cv c2 cexp co caddc co cH cfv vy cv caddc co cmpt
      ccnv cc cc0 csn cdif cima wcel rmanhrange.4 adantr wph vv cv vy vu cc cP
      vu cv c2 cexp co caddc co cmpt ccnv cA cima cP vy cv c2 cexp co caddc co
      cH cfv vy cv caddc co cmpt ccnv cc cc0 csn cdif cima wcel wa vu cA cP vv
      cv wph cP cc wcel vv cv vy vu cc cP vu cv c2 cexp co caddc co cmpt ccnv
      cA cima cP vy cv c2 cexp co caddc co cH cfv vy cv caddc co cmpt ccnv cc
      cc0 csn cdif cima wcel rmanhrange.2 adantr wph vv cv vy vu cc cP vu cv
      c2 cexp co caddc co cmpt ccnv cA cima cP vy cv c2 cexp co caddc co cH
      cfv vy cv caddc co cmpt ccnv cc cc0 csn cdif cima wcel wa vy vu cA cP cH
      vv cv wph cA ccnfld ctopn cfv wcel vv cv vy vu cc cP vu cv c2 cexp co
      caddc co cmpt ccnv cA cima cP vy cv c2 cexp co caddc co cH cfv vy cv
      caddc co cmpt ccnv cc cc0 csn cdif cima wcel rmanhrange.1 adantr wph cP
      cc wcel vv cv vy vu cc cP vu cv c2 cexp co caddc co cmpt ccnv cA cima cP
      vy cv c2 cexp co caddc co cH cfv vy cv caddc co cmpt ccnv cc cc0 csn
      cdif cima wcel rmanhrange.2 adantr wph cH cA cc ccncf co wcel vv cv vy
      vu cc cP vu cv c2 cexp co caddc co cmpt ccnv cA cima cP vy cv c2 cexp co
      caddc co cH cfv vy cv caddc co cmpt ccnv cc cc0 csn cdif cima wcel wph
      cA cc cH rmanhrange.4 rmanhrange.5 rmancn adantr wph vv cv vy vu cc cP
      vu cv c2 cexp co caddc co cmpt ccnv cA cima cP vy cv c2 cexp co caddc co
      cH cfv vy cv caddc co cmpt ccnv cc cc0 csn cdif cima wcel simpr rmanhsx
      rmanpya ffvelcdmd wph vv cv vy vu cc cP vu cv c2 cexp co caddc co cmpt
      ccnv cA cima cP vy cv c2 cexp co caddc co cH cfv vy cv caddc co cmpt
      ccnv cc cc0 csn cdif cima wcel wa vu cA cP vv cv wph cP cc wcel vv cv vy
      vu cc cP vu cv c2 cexp co caddc co cmpt ccnv cA cima cP vy cv c2 cexp co
      caddc co cH cfv vy cv caddc co cmpt ccnv cc cc0 csn cdif cima wcel
      rmanhrange.2 adantr wph vv cv vy vu cc cP vu cv c2 cexp co caddc co cmpt
      ccnv cA cima cP vy cv c2 cexp co caddc co cH cfv vy cv caddc co cmpt
      ccnv cc cc0 csn cdif cima wcel wa vy vu cA cP cH vv cv wph cA ccnfld
      ctopn cfv wcel vv cv vy vu cc cP vu cv c2 cexp co caddc co cmpt ccnv cA
      cima cP vy cv c2 cexp co caddc co cH cfv vy cv caddc co cmpt ccnv cc cc0
      csn cdif cima wcel rmanhrange.1 adantr wph cP cc wcel vv cv vy vu cc cP
      vu cv c2 cexp co caddc co cmpt ccnv cA cima cP vy cv c2 cexp co caddc co
      cH cfv vy cv caddc co cmpt ccnv cc cc0 csn cdif cima wcel rmanhrange.2
      adantr wph cH cA cc ccncf co wcel vv cv vy vu cc cP vu cv c2 cexp co
      caddc co cmpt ccnv cA cima cP vy cv c2 cexp co caddc co cH cfv vy cv
      caddc co cmpt ccnv cc cc0 csn cdif cima wcel wph cA cc cH rmanhrange.4
      rmanhrange.5 rmancn adantr wph vv cv vy vu cc cP vu cv c2 cexp co caddc
      co cmpt ccnv cA cima cP vy cv c2 cexp co caddc co cH cfv vy cv caddc co
      cmpt ccnv cc cc0 csn cdif cima wcel simpr rmanhsx rmanpyc wph vv cv vy
      vu cc cP vu cv c2 cexp co caddc co cmpt ccnv cA cima cP vy cv c2 cexp co
      caddc co cH cfv vy cv caddc co cmpt ccnv cc cc0 csn cdif cima wcel wa cP
      vv cv c2 cexp co caddc co cH cfv c2 cexp co cP vv cv c2 cexp co caddc co
      cP cmin co vv cv c2 cexp co wph vv cv vy vu cc cP vu cv c2 cexp co caddc
      co cmpt ccnv cA cima cP vy cv c2 cexp co caddc co cH cfv vy cv caddc co
      cmpt ccnv cc cc0 csn cdif cima wcel wa vx cv cH cfv c2 cexp co vx cv cP
      cmin co wceq cP vv cv c2 cexp co caddc co cH cfv c2 cexp co cP vv cv c2
      cexp co caddc co cP cmin co wceq vx cA cP vv cv c2 cexp co caddc co vx
      cv cP vv cv c2 cexp co caddc co wceq vx cv cH cfv c2 cexp co cP vv cv c2
      cexp co caddc co cH cfv c2 cexp co vx cv cP cmin co cP vv cv c2 cexp co
      caddc co cP cmin co vx cv cP vv cv c2 cexp co caddc co wceq vx cv cH cfv
      cP vv cv c2 cexp co caddc co cH cfv c2 cexp vx cv cP vv cv c2 cexp co
      caddc co cH fveq2 oveq1d vx cv cP vv cv c2 cexp co caddc co cP cmin
      oveq1 eqeq12d wph vx cv cH cfv c2 cexp co vx cv cP cmin co wceq vx cA
      wral vv cv vy vu cc cP vu cv c2 cexp co caddc co cmpt ccnv cA cima cP vy
      cv c2 cexp co caddc co cH cfv vy cv caddc co cmpt ccnv cc cc0 csn cdif
      cima wcel wph vx cv cH cfv c2 cexp co vx cv cP cmin co wceq vx cA
      rmanhrange.6 ralrimiva adantr wph vv cv vy vu cc cP vu cv c2 cexp co
      caddc co cmpt ccnv cA cima cP vy cv c2 cexp co caddc co cH cfv vy cv
      caddc co cmpt ccnv cc cc0 csn cdif cima wcel wa vu cA cP vv cv wph cP cc
      wcel vv cv vy vu cc cP vu cv c2 cexp co caddc co cmpt ccnv cA cima cP vy
      cv c2 cexp co caddc co cH cfv vy cv caddc co cmpt ccnv cc cc0 csn cdif
      cima wcel rmanhrange.2 adantr wph vv cv vy vu cc cP vu cv c2 cexp co
      caddc co cmpt ccnv cA cima cP vy cv c2 cexp co caddc co cH cfv vy cv
      caddc co cmpt ccnv cc cc0 csn cdif cima wcel wa vy vu cA cP cH vv cv wph
      cA ccnfld ctopn cfv wcel vv cv vy vu cc cP vu cv c2 cexp co caddc co
      cmpt ccnv cA cima cP vy cv c2 cexp co caddc co cH cfv vy cv caddc co
      cmpt ccnv cc cc0 csn cdif cima wcel rmanhrange.1 adantr wph cP cc wcel
      vv cv vy vu cc cP vu cv c2 cexp co caddc co cmpt ccnv cA cima cP vy cv
      c2 cexp co caddc co cH cfv vy cv caddc co cmpt ccnv cc cc0 csn cdif cima
      wcel rmanhrange.2 adantr wph cH cA cc ccncf co wcel vv cv vy vu cc cP vu
      cv c2 cexp co caddc co cmpt ccnv cA cima cP vy cv c2 cexp co caddc co cH
      cfv vy cv caddc co cmpt ccnv cc cc0 csn cdif cima wcel wph cA cc cH
      rmanhrange.4 rmanhrange.5 rmancn adantr wph vv cv vy vu cc cP vu cv c2
      cexp co caddc co cmpt ccnv cA cima cP vy cv c2 cexp co caddc co cH cfv
      vy cv caddc co cmpt ccnv cc cc0 csn cdif cima wcel simpr rmanhsx rmanpya
      rspcdva wph vv cv vy vu cc cP vu cv c2 cexp co caddc co cmpt ccnv cA
      cima cP vy cv c2 cexp co caddc co cH cfv vy cv caddc co cmpt ccnv cc cc0
      csn cdif cima wcel wa cP vv cv c2 cexp co wph cP cc wcel vv cv vy vu cc
      cP vu cv c2 cexp co caddc co cmpt ccnv cA cima cP vy cv c2 cexp co caddc
      co cH cfv vy cv caddc co cmpt ccnv cc cc0 csn cdif cima wcel
      rmanhrange.2 adantr wph vv cv vy vu cc cP vu cv c2 cexp co caddc co cmpt
      ccnv cA cima cP vy cv c2 cexp co caddc co cH cfv vy cv caddc co cmpt
      ccnv cc cc0 csn cdif cima wcel wa vv cv wph vv cv vy vu cc cP vu cv c2
      cexp co caddc co cmpt ccnv cA cima cP vy cv c2 cexp co caddc co cH cfv
      vy cv caddc co cmpt ccnv cc cc0 csn cdif cima wcel wa vu cA cP vv cv wph
      cP cc wcel vv cv vy vu cc cP vu cv c2 cexp co caddc co cmpt ccnv cA cima
      cP vy cv c2 cexp co caddc co cH cfv vy cv caddc co cmpt ccnv cc cc0 csn
      cdif cima wcel rmanhrange.2 adantr wph vv cv vy vu cc cP vu cv c2 cexp
      co caddc co cmpt ccnv cA cima cP vy cv c2 cexp co caddc co cH cfv vy cv
      caddc co cmpt ccnv cc cc0 csn cdif cima wcel wa vy vu cA cP cH vv cv wph
      cA ccnfld ctopn cfv wcel vv cv vy vu cc cP vu cv c2 cexp co caddc co
      cmpt ccnv cA cima cP vy cv c2 cexp co caddc co cH cfv vy cv caddc co
      cmpt ccnv cc cc0 csn cdif cima wcel rmanhrange.1 adantr wph cP cc wcel
      vv cv vy vu cc cP vu cv c2 cexp co caddc co cmpt ccnv cA cima cP vy cv
      c2 cexp co caddc co cH cfv vy cv caddc co cmpt ccnv cc cc0 csn cdif cima
      wcel rmanhrange.2 adantr wph cH cA cc ccncf co wcel vv cv vy vu cc cP vu
      cv c2 cexp co caddc co cmpt ccnv cA cima cP vy cv c2 cexp co caddc co cH
      cfv vy cv caddc co cmpt ccnv cc cc0 csn cdif cima wcel wph cA cc cH
      rmanhrange.4 rmanhrange.5 rmancn adantr wph vv cv vy vu cc cP vu cv c2
      cexp co caddc co cmpt ccnv cA cima cP vy cv c2 cexp co caddc co cH cfv
      vy cv caddc co cmpt ccnv cc cc0 csn cdif cima wcel simpr rmanhsx rmanpyc
      sqcld pncan2d eqtrd wph vv cv vy vu cc cP vu cv c2 cexp co caddc co cmpt
      ccnv cA cima cP vy cv c2 cexp co caddc co cH cfv vy cv caddc co cmpt
      ccnv cc cc0 csn cdif cima wcel wa vy vu cA cP cH vv cv wph cA ccnfld
      ctopn cfv wcel vv cv vy vu cc cP vu cv c2 cexp co caddc co cmpt ccnv cA
      cima cP vy cv c2 cexp co caddc co cH cfv vy cv caddc co cmpt ccnv cc cc0
      csn cdif cima wcel rmanhrange.1 adantr wph cP cc wcel vv cv vy vu cc cP
      vu cv c2 cexp co caddc co cmpt ccnv cA cima cP vy cv c2 cexp co caddc co
      cH cfv vy cv caddc co cmpt ccnv cc cc0 csn cdif cima wcel rmanhrange.2
      adantr wph cH cA cc ccncf co wcel vv cv vy vu cc cP vu cv c2 cexp co
      caddc co cmpt ccnv cA cima cP vy cv c2 cexp co caddc co cH cfv vy cv
      caddc co cmpt ccnv cc cc0 csn cdif cima wcel wph cA cc cH rmanhrange.4
      rmanhrange.5 rmancn adantr wph vv cv vy vu cc cP vu cv c2 cexp co caddc
      co cmpt ccnv cA cima cP vy cv c2 cexp co caddc co cH cfv vy cv caddc co
      cmpt ccnv cc cc0 csn cdif cima wcel simpr rmanhsne rmanhsame wph vv cv
      vy vu cc cP vu cv c2 cexp co caddc co cmpt ccnv cA cima cP vy cv c2 cexp
      co caddc co cH cfv vy cv caddc co cmpt ccnv cc cc0 csn cdif cima wcel wa
      cA cP vv cv c2 cexp co caddc co cH wph vv cv vy vu cc cP vu cv c2 cexp
      co caddc co cmpt ccnv cA cima cP vy cv c2 cexp co caddc co cH cfv vy cv
      caddc co cmpt ccnv cc cc0 csn cdif cima wcel wa cA cc cH wph cA cc cH wf
      vv cv vy vu cc cP vu cv c2 cexp co caddc co cmpt ccnv cA cima cP vy cv
      c2 cexp co caddc co cH cfv vy cv caddc co cmpt ccnv cc cc0 csn cdif cima
      wcel rmanhrange.4 adantr ffnd wph vv cv vy vu cc cP vu cv c2 cexp co
      caddc co cmpt ccnv cA cima cP vy cv c2 cexp co caddc co cH cfv vy cv
      caddc co cmpt ccnv cc cc0 csn cdif cima wcel wa vu cA cP vv cv wph cP cc
      wcel vv cv vy vu cc cP vu cv c2 cexp co caddc co cmpt ccnv cA cima cP vy
      cv c2 cexp co caddc co cH cfv vy cv caddc co cmpt ccnv cc cc0 csn cdif
      cima wcel rmanhrange.2 adantr wph vv cv vy vu cc cP vu cv c2 cexp co
      caddc co cmpt ccnv cA cima cP vy cv c2 cexp co caddc co cH cfv vy cv
      caddc co cmpt ccnv cc cc0 csn cdif cima wcel wa vy vu cA cP cH vv cv wph
      cA ccnfld ctopn cfv wcel vv cv vy vu cc cP vu cv c2 cexp co caddc co
      cmpt ccnv cA cima cP vy cv c2 cexp co caddc co cH cfv vy cv caddc co
      cmpt ccnv cc cc0 csn cdif cima wcel rmanhrange.1 adantr wph cP cc wcel
      vv cv vy vu cc cP vu cv c2 cexp co caddc co cmpt ccnv cA cima cP vy cv
      c2 cexp co caddc co cH cfv vy cv caddc co cmpt ccnv cc cc0 csn cdif cima
      wcel rmanhrange.2 adantr wph cH cA cc ccncf co wcel vv cv vy vu cc cP vu
      cv c2 cexp co caddc co cmpt ccnv cA cima cP vy cv c2 cexp co caddc co cH
      cfv vy cv caddc co cmpt ccnv cc cc0 csn cdif cima wcel wph cA cc cH
      rmanhrange.4 rmanhrange.5 rmancn adantr wph vv cv vy vu cc cP vu cv c2
      cexp co caddc co cmpt ccnv cA cima cP vy cv c2 cexp co caddc co cH cfv
      vy cv caddc co cmpt ccnv cc cc0 csn cdif cima wcel simpr rmanhsx rmanpya
      fnfvelrnd eqeltrrd eqelssd $.
  $( The image of the holomorphic square-root branch is open. This argument
    uses the two possible signs and continuity, without the general open
    mapping theorem. $)
  rmanhopn $p |- ( ph -> ran H e. ( TopOpen ` CCfld ) ) $=
    wph cH crn vy vu cc cP vu cv c2 cexp co caddc co cmpt ccnv cA cima cP vy
      cv c2 cexp co caddc co cH cfv vy cv caddc co cmpt ccnv cc cc0 csn cdif
      cima ccnfld ctopn cfv wph vx vy vu cA cP cH rmanhrange.1 rmanhrange.2
      rmanhrange.3 rmanhrange.4 rmanhrange.5 rmanhrange.6 rmanhrange wph vy vu
      cA cP cH rmanhrange.1 rmanhrange.2 wph cA cc cH rmanhrange.4
      rmanhrange.5 rmancn rmanhsop eqeltrd $.
$}

${
  $d u ph $.
  $d u P $.
  $d u S $.
  rmanps.1 $e |- ( ph -> P e. CC ) $.
  rmanps.2 $e |- ( ph -> S e. ( TopOpen ` CCfld ) ) $.
  $( The inverse polynomial is holomorphic on every open set. $)
  rmanpshol $p |- ( ph -> S C_ dom ( CC _D ( u e. S |-> ( P + ( u ^ 2 ) ) ) )
    ) $=
    wph cS cS cc vu cS cP vu cv c2 cexp co caddc co cmpt cdv co cdm cS ssid
      wph cc vu cS cP vu cv c2 cexp co caddc co cmpt cdv co cdm vu cS cc0 c1
      vu cv cmul co c1 vu cv cmul co caddc co caddc co cmpt cdm cS wph cc vu
      cS cP vu cv c2 cexp co caddc co cmpt cdv co vu cS cc0 c1 vu cv cmul co
      c1 vu cv cmul co caddc co caddc co cmpt wph vu cP cc0 vu cv c2 cexp co
      c1 vu cv cmul co c1 vu cv cmul co caddc co cc cc cc cS cc cr cc cpr wcel
      wph cnelprrecn a1i wph cP cc wcel vu cv cS wcel rmanps.1 adantr wph vu
      cv cS wcel wa 0cnd wph vu cS cP cc cc cr cc cpr wcel wph cnelprrecn a1i
      wph cS ccnfld ctopn cfv ccnfld ctopn cfv cc crest co rmanps.2 ccnfld
      ctopn cfv ctop wcel ccnfld ctopn cfv cc crest co ccnfld ctopn cfv wceq
      ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtop ccnfld ctopn cfv ctop cc
      unicntop restid ax-mp eleqtrrdi rmanps.1 dvmptconst wph vu cv cS wcel wa
      vu cv wph cS cc vu cv wph cS rmanps.2 rmanopss sselda sqcld wph vu cv cS
      wcel wa c1 vu cv cmul co c1 vu cv cmul co wph vu cv cS wcel wa c1 vu cv
      wph vu cv cS wcel wa 1cnd wph cS cc vu cv wph cS rmanps.2 rmanopss
      sselda mulcld wph vu cv cS wcel wa c1 vu cv wph vu cv cS wcel wa 1cnd
      wph cS cc vu cv wph cS rmanps.2 rmanopss sselda mulcld addcld wph cc vu
      cS vu cv c2 cexp co cmpt cdv co cc vu cS vu cv vu cv cmul co cmpt cdv co
      vu cS c1 vu cv cmul co c1 vu cv cmul co caddc co cmpt wph vu cS vu cv c2
      cexp co cmpt vu cS vu cv vu cv cmul co cmpt cc cdv wph vu cS vu cv c2
      cexp co vu cv vu cv cmul co wph vu cv cS wcel wa vu cv wph cS cc vu cv
      wph cS rmanps.2 rmanopss sselda sqvald mpteq2dva oveq2d wph vu vu cv c1
      vu cv c1 cc cc cc cS cc cr cc cpr wcel wph cnelprrecn a1i wph cS cc vu
      cv wph cS rmanps.2 rmanopss sselda wph vu cv cS wcel wa 1cnd wph vu cS
      cc cc cr cc cpr wcel wph cnelprrecn a1i wph cS ccnfld ctopn cfv ccnfld
      ctopn cfv cc crest co rmanps.2 ccnfld ctopn cfv ctop wcel ccnfld ctopn
      cfv cc crest co ccnfld ctopn cfv wceq ccnfld ctopn cfv ccnfld ctopn cfv
      eqid cnfldtop ccnfld ctopn cfv ctop cc unicntop restid ax-mp eleqtrrdi
      dvmptidg wph cS cc vu cv wph cS rmanps.2 rmanopss sselda wph vu cv cS
      wcel wa 1cnd wph vu cS cc cc cr cc cpr wcel wph cnelprrecn a1i wph cS
      ccnfld ctopn cfv ccnfld ctopn cfv cc crest co rmanps.2 ccnfld ctopn cfv
      ctop wcel ccnfld ctopn cfv cc crest co ccnfld ctopn cfv wceq ccnfld
      ctopn cfv ccnfld ctopn cfv eqid cnfldtop ccnfld ctopn cfv ctop cc
      unicntop restid ax-mp eleqtrrdi dvmptidg dvmptmul eqtrd dvmptadd dmeqd
      wph vu vu cS cc0 c1 vu cv cmul co c1 vu cv cmul co caddc co caddc co
      cmpt cS cc0 c1 vu cv cmul co c1 vu cv cmul co caddc co caddc co cc vu cS
      cc0 c1 vu cv cmul co c1 vu cv cmul co caddc co caddc co cmpt eqid wph vu
      cv cS wcel wa cc0 c1 vu cv cmul co c1 vu cv cmul co caddc co wph vu cv
      cS wcel wa 0cnd wph vu cv cS wcel wa c1 vu cv cmul co c1 vu cv cmul co
      wph vu cv cS wcel wa c1 vu cv wph vu cv cS wcel wa 1cnd wph cS cc vu cv
      wph cS rmanps.2 rmanopss sselda mulcld wph vu cv cS wcel wa c1 vu cv wph
      vu cv cS wcel wa 1cnd wph cS cc vu cv wph cS rmanps.2 rmanopss sselda
      mulcld addcld addcld dmmptd eqtrd sseqtrrid $.
  $( The inverse polynomial takes values in the complex plane. $)
  rmanpsf $p |- ( ph -> ( u e. S |-> ( P + ( u ^ 2 ) ) ) : S --> CC ) $=
    wph vu cS cP vu cv c2 cexp co caddc co cc wph vu cv cS wcel wa cP vu cv c2
      cexp co wph cP cc wcel vu cv cS wcel rmanps.1 adantr wph vu cv cS wcel
      wa vu cv wph cS cc vu cv wph cS rmanps.2 rmanopss sselda sqcld addcld
      fmpttd $.
$}

${
  $d x ph $.
  $d x A $.
  $d x H $.
  $d x P $.
  $d u y $.
  $d u ph $.
  $d u A $.
  $d u P $.
  $d u H $.
  $d y A $.
  $d y P $.
  $d y H $.
  $d y ph $.
  $d x u $.
  $d x y $.
  rmanhinv.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmanhinv.2 $e |- ( ph -> P e. CC ) $.
  rmanhinv.3 $e |- ( ph -> -. P e. A ) $.
  rmanhinv.4 $e |- ( ph -> H : A --> CC ) $.
  rmanhinv.5 $e |- ( ph -> A C_ dom ( CC _D H ) ) $.
  rmanhinv.6 $e |- ( ( ph /\ x e. A ) -> ( ( H ` x ) ^ 2 ) = ( x - P ) ) $.
  $( The inverse of the root branch on its range is holomorphic. $)
  rmanhinv $p |- ( ph -> ran H C_ dom ( CC _D `' H ) ) $=
    wph cA cH crn cH vu cH crn cP vu cv c2 cexp co caddc co cmpt wph cA cc cH
      wf1 cA cH crn cH wf1o wph vx cA cP cH rmanhinv.1 rmanhinv.2 rmanhinv.3
      rmanhinv.4 rmanhinv.5 rmanhinv.6 rmanhinj cA cc cH f1f1orn syl wph vu cP
      cH crn rmanhinv.2 wph vx cA cP cH rmanhinv.1 rmanhinv.2 rmanhinv.3
      rmanhinv.4 rmanhinv.5 rmanhinv.6 rmanhopn rmanpsf wph vu cP cH crn
      rmanhinv.2 wph vx cA cP cH rmanhinv.1 rmanhinv.2 rmanhinv.3 rmanhinv.4
      rmanhinv.5 rmanhinv.6 rmanhopn rmanpshol wph vx vu cA cP cH crn cH
      rmanhinv.1 rmanhinv.2 rmanhinv.3 rmanhinv.4 rmanhinv.5 rmanhinv.6 cH crn
      cH crn wss wph cH crn ssid a1i rmanhleft rmlinv $.
  $( The root is a biholomorphism onto its image. $)
  rmanhbh $p |- ( ph -> ( H : A -1-1-onto-> ran H /\ A C_ dom ( CC _D H ) /\
    ran H C_ dom ( CC _D `' H ) ) ) $=
    wph cA cH crn cH wf1o cA cc cH cdv co cdm wss cH crn cc cH ccnv cdv co cdm
      wss wph cA cc cH wf1 cA cH crn cH wf1o wph vx cA cP cH rmanhinv.1
      rmanhinv.2 rmanhinv.3 rmanhinv.4 rmanhinv.5 rmanhinv.6 rmanhinj cA cc cH
      f1f1orn syl rmanhinv.5 wph vx cA cP cH rmanhinv.1 rmanhinv.2 rmanhinv.3
      rmanhinv.4 rmanhinv.5 rmanhinv.6 rmanhinv 3jca $.
$}

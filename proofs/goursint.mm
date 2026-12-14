${
  $d k M $.
  $d k N $.
  $d k F $.
  $d k G $.
  $d k ph $.
  rmgoursorder.1 $e |- ( ph -> M e. NN ) $.
  rmgoursorder.2 $e |- ( ph -> N e. NN ) $.
  rmgoursorder.s1 $e |- ( ( ph /\ k e. NN ) -> ( F ` k ) e. RR ) $.
  rmgoursorder.s2 $e |- ( ( ph /\ k e. NN ) -> ( G ` k ) e. RR ) $.
  rmgoursorder.s3 $e |- ( ( ph /\ k e. NN ) -> ( F ` k ) <_ ( F ` ( k + 1 ) )
    ) $.
  rmgoursorder.s4 $e |- ( ( ph /\ k e. NN ) -> ( G ` ( k + 1 ) ) <_ ( G ` k )
    ) $.
  rmgoursorder.m $e |- ( ph -> ( F ` M ) <_ ( G ` M ) ) $.
  rmgoursorder.n $e |- ( ph -> ( F ` N ) <_ ( G ` N ) ) $.
  $( In any sequence of nested closed intervals every left endpoint is at most
    every right endpoint. $)
  rmgoursorder $p |- ( ph -> ( F ` M ) <_ ( G ` N ) ) $=
    wph cM cN cle wbr cN cM cle wbr wo cM cF cfv cN cG cfv cle wbr wph cM cN
      wph cM rmgoursorder.1 nnred wph cN rmgoursorder.2 nnred letrid wph cM cN
      cle wbr cM cF cfv cN cG cfv cle wbr cN cM cle wbr wph cM cN cle wbr cM
      cF cfv cN cG cfv cle wbr wph cM cN cle wbr wa cM cF cfv cN cF cfv cN cG
      cfv wph cM cF cfv cr wcel cM cN cle wbr wph vk cv cF cfv cr wcel cM cF
      cfv cr wcel vk cn cM vk cv cM wceq vk cv cF cfv cM cF cfv cr vk cv cM
      wceq vk cv cM cF vk cv cM wceq id fveq2d eleq1d wph vk cv cF cfv cr wcel
      vk cn rmgoursorder.s1 ralrimiva rmgoursorder.1 rspcdva adantr wph cN cF
      cfv cr wcel cM cN cle wbr wph vk cv cF cfv cr wcel cN cF cfv cr wcel vk
      cn cN vk cv cN wceq vk cv cF cfv cN cF cfv cr vk cv cN wceq vk cv cN cF
      vk cv cN wceq id fveq2d eleq1d wph vk cv cF cfv cr wcel vk cn
      rmgoursorder.s1 ralrimiva rmgoursorder.2 rspcdva adantr wph cN cG cfv cr
      wcel cM cN cle wbr wph vk cv cG cfv cr wcel cN cG cfv cr wcel vk cn cN
      vk cv cN wceq vk cv cG cfv cN cG cfv cr vk cv cN wceq vk cv cN cG vk cv
      cN wceq id fveq2d eleq1d wph vk cv cG cfv cr wcel vk cn rmgoursorder.s2
      ralrimiva rmgoursorder.2 rspcdva adantr wph cM cN cle wbr wa vk cF cM cN
      wph cM cN cle wbr wa cN cM cuz cfv wcel cM cz wcel cN cz wcel cM cN cle
      wbr w3a wph cM cN cle wbr wa cM cz wcel cN cz wcel cM cN cle wbr wph cM
      cz wcel cM cN cle wbr wph cM rmgoursorder.1 nnzd adantr wph cN cz wcel
      cM cN cle wbr wph cN rmgoursorder.2 nnzd adantr wph cM cN cle wbr simpr
      3jca cN cM cuz cfv wcel cM cz wcel cN cz wcel cM cN cle wbr w3a wb wph
      cM cN cle wbr wa cM cN eluz2 a1i mpbird wph cM cN cle wbr wa vk cv cM cN
      cfz co wcel wa wph vk cv cn wcel wa vk cv cF cfv cr wcel wph cM cN cle
      wbr wa vk cv cM cN cfz co wcel wa wph vk cv cn wcel wph cM cN cle wbr wa
      wph vk cv cM cN cfz co wcel wph cM cN cle wbr simpl adantr wph cM cN cle
      wbr wa cM cN cfz co cn vk cv wph cM cN cfz co cn wss cM cN cle wbr wph
      cM cn wcel cM cN cfz co cn wss rmgoursorder.1 cM cN fzssnn syl adantr
      sselda jca rmgoursorder.s1 syl wph cM cN cle wbr wa vk cv cM cN c1 cmin
      co cfz co wcel wa wph vk cv cn wcel wa vk cv cF cfv vk cv c1 caddc co cF
      cfv cle wbr wph cM cN cle wbr wa vk cv cM cN c1 cmin co cfz co wcel wa
      wph vk cv cn wcel wph cM cN cle wbr wa wph vk cv cM cN c1 cmin co cfz co
      wcel wph cM cN cle wbr simpl adantr wph cM cN cle wbr wa cM cN c1 cmin
      co cfz co cn vk cv wph cM cN c1 cmin co cfz co cn wss cM cN cle wbr wph
      cM cn wcel cM cN c1 cmin co cfz co cn wss rmgoursorder.1 cM cN c1 cmin
      co fzssnn syl adantr sselda jca rmgoursorder.s3 syl monoord wph cN cF
      cfv cN cG cfv cle wbr cM cN cle wbr rmgoursorder.n adantr letrd ex wph
      cN cM cle wbr cM cF cfv cN cG cfv cle wbr wph cN cM cle wbr wa cM cF cfv
      cM cG cfv cN cG cfv wph cM cF cfv cr wcel cN cM cle wbr wph vk cv cF cfv
      cr wcel cM cF cfv cr wcel vk cn cM vk cv cM wceq vk cv cF cfv cM cF cfv
      cr vk cv cM wceq vk cv cM cF vk cv cM wceq id fveq2d eleq1d wph vk cv cF
      cfv cr wcel vk cn rmgoursorder.s1 ralrimiva rmgoursorder.1 rspcdva
      adantr wph cM cG cfv cr wcel cN cM cle wbr wph vk cv cG cfv cr wcel cM
      cG cfv cr wcel vk cn cM vk cv cM wceq vk cv cG cfv cM cG cfv cr vk cv cM
      wceq vk cv cM cG vk cv cM wceq id fveq2d eleq1d wph vk cv cG cfv cr wcel
      vk cn rmgoursorder.s2 ralrimiva rmgoursorder.1 rspcdva adantr wph cN cG
      cfv cr wcel cN cM cle wbr wph vk cv cG cfv cr wcel cN cG cfv cr wcel vk
      cn cN vk cv cN wceq vk cv cG cfv cN cG cfv cr vk cv cN wceq vk cv cN cG
      vk cv cN wceq id fveq2d eleq1d wph vk cv cG cfv cr wcel vk cn
      rmgoursorder.s2 ralrimiva rmgoursorder.2 rspcdva adantr wph cM cF cfv cM
      cG cfv cle wbr cN cM cle wbr rmgoursorder.m adantr wph cN cM cle wbr wa
      vk cG cN cM wph cN cM cle wbr wa cM cN cuz cfv wcel cN cz wcel cM cz
      wcel cN cM cle wbr w3a wph cN cM cle wbr wa cN cz wcel cM cz wcel cN cM
      cle wbr wph cN cz wcel cN cM cle wbr wph cN rmgoursorder.2 nnzd adantr
      wph cM cz wcel cN cM cle wbr wph cM rmgoursorder.1 nnzd adantr wph cN cM
      cle wbr simpr 3jca cM cN cuz cfv wcel cN cz wcel cM cz wcel cN cM cle
      wbr w3a wb wph cN cM cle wbr wa cN cM eluz2 a1i mpbird wph cN cM cle wbr
      wa vk cv cN cM cfz co wcel wa wph vk cv cn wcel wa vk cv cG cfv cr wcel
      wph cN cM cle wbr wa vk cv cN cM cfz co wcel wa wph vk cv cn wcel wph cN
      cM cle wbr wa wph vk cv cN cM cfz co wcel wph cN cM cle wbr simpl adantr
      wph cN cM cle wbr wa cN cM cfz co cn vk cv wph cN cM cfz co cn wss cN cM
      cle wbr wph cN cn wcel cN cM cfz co cn wss rmgoursorder.2 cN cM fzssnn
      syl adantr sselda jca rmgoursorder.s2 syl wph cN cM cle wbr wa vk cv cN
      cM c1 cmin co cfz co wcel wa wph vk cv cn wcel wa vk cv c1 caddc co cG
      cfv vk cv cG cfv cle wbr wph cN cM cle wbr wa vk cv cN cM c1 cmin co cfz
      co wcel wa wph vk cv cn wcel wph cN cM cle wbr wa wph vk cv cN cM c1
      cmin co cfz co wcel wph cN cM cle wbr simpl adantr wph cN cM cle wbr wa
      cN cM c1 cmin co cfz co cn vk cv wph cN cM c1 cmin co cfz co cn wss cN
      cM cle wbr wph cN cn wcel cN cM c1 cmin co cfz co cn wss rmgoursorder.2
      cN cM c1 cmin co fzssnn syl adantr sselda jca rmgoursorder.s4 syl
      monoord2 letrd ex jaod mpd $.
$}

${
  $d i j k $.
  $d i F $.
  $d i G $.
  $d i N $.
  $d i ph $.
  $d j F $.
  $d j G $.
  $d j N $.
  $d j ph $.
  $d k F $.
  $d k G $.
  $d k N $.
  $d k ph $.
  rmgoursub.1 $e |- ( ( ph /\ k e. NN ) -> ( F ` k ) e. RR ) $.
  rmgoursub.2 $e |- ( ( ph /\ k e. NN ) -> ( G ` k ) e. RR ) $.
  rmgoursub.3 $e |- ( ( ph /\ k e. NN ) -> ( F ` k ) <_ ( G ` k ) ) $.
  rmgoursub.4 $e |- ( ( ph /\ k e. NN ) -> ( F ` k ) <_ ( F ` ( k + 1 ) ) ) $.
  rmgoursub.5 $e |- ( ( ph /\ k e. NN ) -> ( G ` ( k + 1 ) ) <_ ( G ` k ) ) $.
  rmgoursub.n $e |- ( ph -> N e. NN ) $.
  $( Each right endpoint is a bound for all left endpoints. $)
  rmgoursub $p |- ( ph -> A. i e. NN ( F ` i ) <_ ( G ` N ) ) $=
    wph vi cv cF cfv cN cG cfv cle wbr vi cn wph vi cv cn wcel wa vk cF cG vi
      cv cN wph vi cv cn wcel simpr wph cN cn wcel vi cv cn wcel rmgoursub.n
      adantr wph vk cv cn wcel vk cv cF cfv cr wcel vi cv cn wcel rmgoursub.1
      adantlr wph vk cv cn wcel vk cv cG cfv cr wcel vi cv cn wcel rmgoursub.2
      adantlr wph vk cv cn wcel vk cv cF cfv vk cv c1 caddc co cF cfv cle wbr
      vi cv cn wcel rmgoursub.4 adantlr wph vk cv cn wcel vk cv c1 caddc co cG
      cfv vk cv cG cfv cle wbr vi cv cn wcel rmgoursub.5 adantlr wph vi cv cn
      wcel wa vk cv cF cfv vk cv cG cfv cle wbr vi cv cF cfv vi cv cG cfv cle
      wbr vk cn vi cv vk cv vi cv wceq vk cv cF cfv vi cv cF cfv vk cv cG cfv
      vi cv cG cfv cle vk cv vi cv wceq vk cv vi cv cF vk cv vi cv wceq id
      fveq2d vk cv vi cv wceq vk cv vi cv cG vk cv vi cv wceq id fveq2d
      breq12d wph vk cv cF cfv vk cv cG cfv cle wbr vk cn wral vi cv cn wcel
      wph vk cv cF cfv vk cv cG cfv cle wbr vk cn rmgoursub.3 ralrimiva adantr
      wph vi cv cn wcel simpr rspcdva wph vi cv cn wcel wa vk cv cF cfv vk cv
      cG cfv cle wbr cN cF cfv cN cG cfv cle wbr vk cn cN vk cv cN wceq vk cv
      cF cfv cN cF cfv vk cv cG cfv cN cG cfv cle vk cv cN wceq vk cv cN cF vk
      cv cN wceq id fveq2d vk cv cN wceq vk cv cN cG vk cv cN wceq id fveq2d
      breq12d wph vk cv cF cfv vk cv cG cfv cle wbr vk cn wral vi cv cn wcel
      wph vk cv cF cfv vk cv cG cfv cle wbr vk cn rmgoursub.3 ralrimiva adantr
      wph cN cn wcel vi cv cn wcel rmgoursub.n adantr rspcdva rmgoursorder
      ralrimiva $.
$}

${
  $d i j k a l $.
  $d i F $.
  $d i G $.
  $d i ph $.
  $d j F $.
  $d j G $.
  $d j ph $.
  $d k F $.
  $d k G $.
  $d k ph $.
  $d a F $.
  $d a G $.
  $d a ph $.
  $d l F $.
  $d l G $.
  $d l ph $.
  rmgoursinterval.1 $e |- ( ( ph /\ k e. NN ) -> ( F ` k ) e. RR ) $.
  rmgoursinterval.2 $e |- ( ( ph /\ k e. NN ) -> ( G ` k ) e. RR ) $.
  rmgoursinterval.3 $e |- ( ( ph /\ k e. NN ) -> ( F ` k ) <_ ( G ` k ) ) $.
  rmgoursinterval.4 $e |- ( ( ph /\ k e. NN ) -> ( F ` k ) <_ ( F ` ( k + 1 )
    ) ) $.
  rmgoursinterval.5 $e |- ( ( ph /\ k e. NN ) -> ( G ` ( k + 1 ) ) <_ ( G ` k
    ) ) $.
  $( The supremum of the left endpoints belongs to every member of the nested
    sequence of intervals. $)
  rmgoursinterval $p |- ( ph -> E. a e. RR A. l e. NN a e. ( ( F ` l ) [,] ( G
    ` l ) ) ) $=
    wph va cv vl cv cF cfv vl cv cG cfv cicc co wcel vl cn wral vi cn vi cv cF
      cfv cmpt crn cr clt csup vl cv cF cfv vl cv cG cfv cicc co wcel vl cn
      wral va vi cn vi cv cF cfv cmpt crn cr clt csup cr va cv vi cn vi cv cF
      cfv cmpt crn cr clt csup wceq va cv vl cv cF cfv vl cv cG cfv cicc co
      wcel vi cn vi cv cF cfv cmpt crn cr clt csup vl cv cF cfv vl cv cG cfv
      cicc co wcel vl cn va cv vi cn vi cv cF cfv cmpt crn cr clt csup wceq va
      cv vi cn vi cv cF cfv cmpt crn cr clt csup vl cv cF cfv vl cv cG cfv
      cicc co va cv vi cn vi cv cF cfv cmpt crn cr clt csup wceq id eleq1d
      ralbidv wph vi cn vi cv cF cfv cmpt crn cr clt csup cr wcel vi cv cF cfv
      vi cn vi cv cF cfv cmpt crn cr clt csup cle wbr vi cn wral wph vi vj cn
      vi cv cF cfv vi cn vi cv cF cfv cmpt crn cr clt csup vi cn vi cv cF cfv
      cmpt cn c0 wne wph nnn0 a1i wph vi cv cn wcel wa vk cv cF cfv cr wcel vi
      cv cF cfv cr wcel vk cn vi cv vk cv vi cv wceq vk cv cF cfv vi cv cF cfv
      cr vk cv vi cv wceq vk cv vi cv cF vk cv vi cv wceq id fveq2d eleq1d wph
      vk cv cF cfv cr wcel vk cn wral vi cv cn wcel wph vk cv cF cfv cr wcel
      vk cn rmgoursinterval.1 ralrimiva adantr wph vi cv cn wcel simpr rspcdva
      wph vi cv cF cfv vj cv cle wbr vi cn wral vi cv cF cfv c1 cG cfv cle wbr
      vi cn wral vj c1 cG cfv cr vj cv c1 cG cfv wceq vi cv cF cfv vj cv cle
      wbr vi cv cF cfv c1 cG cfv cle wbr vi cn vj cv c1 cG cfv wceq vj cv c1
      cG cfv vi cv cF cfv cle vj cv c1 cG cfv wceq id breq2d ralbidv wph vk cv
      cG cfv cr wcel c1 cG cfv cr wcel vk cn c1 vk cv c1 wceq vk cv cG cfv c1
      cG cfv cr vk cv c1 wceq vk cv c1 cG vk cv c1 wceq id fveq2d eleq1d wph
      vk cv cG cfv cr wcel vk cn rmgoursinterval.2 ralrimiva c1 cn wcel wph
      1nn a1i rspcdva wph vi vk cF cG c1 rmgoursinterval.1 rmgoursinterval.2
      rmgoursinterval.3 rmgoursinterval.4 rmgoursinterval.5 c1 cn wcel wph 1nn
      a1i rmgoursub rspcedvdw vi cn vi cv cF cfv cmpt eqid vi cn vi cv cF cfv
      cmpt crn cr clt csup eqid suprnmpt simpld wph vi cn vi cv cF cfv cmpt
      crn cr clt csup vl cv cF cfv vl cv cG cfv cicc co wcel vl cn wph vl cv
      cn wcel wa vl cv cF cfv vl cv cG cfv vi cn vi cv cF cfv cmpt crn cr clt
      csup wph vl cv cn wcel wa vk cv cF cfv cr wcel vl cv cF cfv cr wcel vk
      cn vl cv vk cv vl cv wceq vk cv cF cfv vl cv cF cfv cr vk cv vl cv wceq
      vk cv vl cv cF vk cv vl cv wceq id fveq2d eleq1d wph vk cv cF cfv cr
      wcel vk cn wral vl cv cn wcel wph vk cv cF cfv cr wcel vk cn
      rmgoursinterval.1 ralrimiva adantr wph vl cv cn wcel simpr rspcdva wph
      vl cv cn wcel wa vk cv cG cfv cr wcel vl cv cG cfv cr wcel vk cn vl cv
      vk cv vl cv wceq vk cv cG cfv vl cv cG cfv cr vk cv vl cv wceq vk cv vl
      cv cG vk cv vl cv wceq id fveq2d eleq1d wph vk cv cG cfv cr wcel vk cn
      wral vl cv cn wcel wph vk cv cG cfv cr wcel vk cn rmgoursinterval.2
      ralrimiva adantr wph vl cv cn wcel simpr rspcdva wph vi cn vi cv cF cfv
      cmpt crn cr clt csup cr wcel vl cv cn wcel wph vi cn vi cv cF cfv cmpt
      crn cr clt csup cr wcel vi cv cF cfv vi cn vi cv cF cfv cmpt crn cr clt
      csup cle wbr vi cn wral wph vi vj cn vi cv cF cfv vi cn vi cv cF cfv
      cmpt crn cr clt csup vi cn vi cv cF cfv cmpt cn c0 wne wph nnn0 a1i wph
      vi cv cn wcel wa vk cv cF cfv cr wcel vi cv cF cfv cr wcel vk cn vi cv
      vk cv vi cv wceq vk cv cF cfv vi cv cF cfv cr vk cv vi cv wceq vk cv vi
      cv cF vk cv vi cv wceq id fveq2d eleq1d wph vk cv cF cfv cr wcel vk cn
      wral vi cv cn wcel wph vk cv cF cfv cr wcel vk cn rmgoursinterval.1
      ralrimiva adantr wph vi cv cn wcel simpr rspcdva wph vi cv cF cfv vj cv
      cle wbr vi cn wral vi cv cF cfv c1 cG cfv cle wbr vi cn wral vj c1 cG
      cfv cr vj cv c1 cG cfv wceq vi cv cF cfv vj cv cle wbr vi cv cF cfv c1
      cG cfv cle wbr vi cn vj cv c1 cG cfv wceq vj cv c1 cG cfv vi cv cF cfv
      cle vj cv c1 cG cfv wceq id breq2d ralbidv wph vk cv cG cfv cr wcel c1
      cG cfv cr wcel vk cn c1 vk cv c1 wceq vk cv cG cfv c1 cG cfv cr vk cv c1
      wceq vk cv c1 cG vk cv c1 wceq id fveq2d eleq1d wph vk cv cG cfv cr wcel
      vk cn rmgoursinterval.2 ralrimiva c1 cn wcel wph 1nn a1i rspcdva wph vi
      vk cF cG c1 rmgoursinterval.1 rmgoursinterval.2 rmgoursinterval.3
      rmgoursinterval.4 rmgoursinterval.5 c1 cn wcel wph 1nn a1i rmgoursub
      rspcedvdw vi cn vi cv cF cfv cmpt eqid vi cn vi cv cF cfv cmpt crn cr
      clt csup eqid suprnmpt simpld adantr wph vl cv cn wcel wa vi vj cn vi cv
      cF cfv vl cv vl cv cF cfv wph vl cv cn wcel wa vi nfv wph vi cv cn wcel
      vi cv cF cfv cr wcel vl cv cn wcel wph vi cv cn wcel wa vk cv cF cfv cr
      wcel vi cv cF cfv cr wcel vk cn vi cv vk cv vi cv wceq vk cv cF cfv vi
      cv cF cfv cr vk cv vi cv wceq vk cv vi cv cF vk cv vi cv wceq id fveq2d
      eleq1d wph vk cv cF cfv cr wcel vk cn wral vi cv cn wcel wph vk cv cF
      cfv cr wcel vk cn rmgoursinterval.1 ralrimiva adantr wph vi cv cn wcel
      simpr rspcdva adantlr wph vi cv cF cfv vj cv cle wbr vi cn wral vj cr
      wrex vl cv cn wcel wph vi cv cF cfv vj cv cle wbr vi cn wral vi cv cF
      cfv c1 cG cfv cle wbr vi cn wral vj c1 cG cfv cr vj cv c1 cG cfv wceq vi
      cv cF cfv vj cv cle wbr vi cv cF cfv c1 cG cfv cle wbr vi cn vj cv c1 cG
      cfv wceq vj cv c1 cG cfv vi cv cF cfv cle vj cv c1 cG cfv wceq id breq2d
      ralbidv wph vk cv cG cfv cr wcel c1 cG cfv cr wcel vk cn c1 vk cv c1
      wceq vk cv cG cfv c1 cG cfv cr vk cv c1 wceq vk cv c1 cG vk cv c1 wceq
      id fveq2d eleq1d wph vk cv cG cfv cr wcel vk cn rmgoursinterval.2
      ralrimiva c1 cn wcel wph 1nn a1i rspcdva wph vi vk cF cG c1
      rmgoursinterval.1 rmgoursinterval.2 rmgoursinterval.3 rmgoursinterval.4
      rmgoursinterval.5 c1 cn wcel wph 1nn a1i rmgoursub rspcedvdw adantr wph
      vl cv cn wcel simpr wph vl cv cn wcel wa vk cv cF cfv cr wcel vl cv cF
      cfv cr wcel vk cn vl cv vk cv vl cv wceq vk cv cF cfv vl cv cF cfv cr vk
      cv vl cv wceq vk cv vl cv cF vk cv vl cv wceq id fveq2d eleq1d wph vk cv
      cF cfv cr wcel vk cn wral vl cv cn wcel wph vk cv cF cfv cr wcel vk cn
      rmgoursinterval.1 ralrimiva adantr wph vl cv cn wcel simpr rspcdva vi cv
      vl cv wceq vi cv vl cv cF vi cv vl cv wceq id fveq2d suprubrnmpt2 wph vl
      cv cn wcel wa vi cn vi cv cF cfv cmpt crn cr clt csup vl cv cG cfv cle
      wbr vi cv cF cfv vl cv cG cfv cle wbr vi cn wral wph vl cv cn wcel wa vi
      vk cF cG vl cv wph vk cv cn wcel vk cv cF cfv cr wcel vl cv cn wcel
      rmgoursinterval.1 adantlr wph vk cv cn wcel vk cv cG cfv cr wcel vl cv
      cn wcel rmgoursinterval.2 adantlr wph vk cv cn wcel vk cv cF cfv vk cv
      cG cfv cle wbr vl cv cn wcel rmgoursinterval.3 adantlr wph vk cv cn wcel
      vk cv cF cfv vk cv c1 caddc co cF cfv cle wbr vl cv cn wcel
      rmgoursinterval.4 adantlr wph vk cv cn wcel vk cv c1 caddc co cG cfv vk
      cv cG cfv cle wbr vl cv cn wcel rmgoursinterval.5 adantlr wph vl cv cn
      wcel simpr rmgoursub wph vl cv cn wcel wa vi vj cn vi cv cF cfv vl cv cG
      cfv wph vl cv cn wcel wa vi nfv cn c0 wne wph vl cv cn wcel wa nnn0 a1i
      wph vi cv cn wcel vi cv cF cfv cr wcel vl cv cn wcel wph vi cv cn wcel
      wa vk cv cF cfv cr wcel vi cv cF cfv cr wcel vk cn vi cv vk cv vi cv
      wceq vk cv cF cfv vi cv cF cfv cr vk cv vi cv wceq vk cv vi cv cF vk cv
      vi cv wceq id fveq2d eleq1d wph vk cv cF cfv cr wcel vk cn wral vi cv cn
      wcel wph vk cv cF cfv cr wcel vk cn rmgoursinterval.1 ralrimiva adantr
      wph vi cv cn wcel simpr rspcdva adantlr wph vi cv cF cfv vj cv cle wbr
      vi cn wral vj cr wrex vl cv cn wcel wph vi cv cF cfv vj cv cle wbr vi cn
      wral vi cv cF cfv c1 cG cfv cle wbr vi cn wral vj c1 cG cfv cr vj cv c1
      cG cfv wceq vi cv cF cfv vj cv cle wbr vi cv cF cfv c1 cG cfv cle wbr vi
      cn vj cv c1 cG cfv wceq vj cv c1 cG cfv vi cv cF cfv cle vj cv c1 cG cfv
      wceq id breq2d ralbidv wph vk cv cG cfv cr wcel c1 cG cfv cr wcel vk cn
      c1 vk cv c1 wceq vk cv cG cfv c1 cG cfv cr vk cv c1 wceq vk cv c1 cG vk
      cv c1 wceq id fveq2d eleq1d wph vk cv cG cfv cr wcel vk cn
      rmgoursinterval.2 ralrimiva c1 cn wcel wph 1nn a1i rspcdva wph vi vk cF
      cG c1 rmgoursinterval.1 rmgoursinterval.2 rmgoursinterval.3
      rmgoursinterval.4 rmgoursinterval.5 c1 cn wcel wph 1nn a1i rmgoursub
      rspcedvdw adantr wph vl cv cn wcel wa vk cv cG cfv cr wcel vl cv cG cfv
      cr wcel vk cn vl cv vk cv vl cv wceq vk cv cG cfv vl cv cG cfv cr vk cv
      vl cv wceq vk cv vl cv cG vk cv vl cv wceq id fveq2d eleq1d wph vk cv cG
      cfv cr wcel vk cn wral vl cv cn wcel wph vk cv cG cfv cr wcel vk cn
      rmgoursinterval.2 ralrimiva adantr wph vl cv cn wcel simpr rspcdva
      suprleubrnmpt mpbird eliccd ralrimiva rspcedvdw $.
$}

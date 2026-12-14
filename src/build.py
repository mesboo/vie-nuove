h=open('src/head.html').read();s=open('src/app.js').read();d=open('src/demo.json').read().replace('</','<\\/')
open('index.html','w').write(h+'<script type="application/json" id="demo-data">'+d+'</script>\n<script>\n'+s+'</script>\n</body>\n</html>\n')

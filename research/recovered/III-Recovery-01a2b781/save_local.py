from http.server import BaseHTTPRequestHandler, HTTPServer
class View(BaseHTTPRequestHandler):
 def do_GET(self):
  if self.path!='/paper': self.send_error(404);return
  page=b"""<!doctype html><meta charset=utf-8><title>III local archive</title><h1>Save the recovered III papers</h1>
<p>Only the local browser handles the text. Paste a UTF-8 document below.</p>
<textarea rows=16 cols=80 aria-label="Recovered paper"></textarea><br>
<button onclick="save('III-Where-We-Came-Closest.md')">Save history</button>
<button onclick="save('III-Disjoint-Wilson-Loops.md')">Save Wilson</button><output></output>
<script>function save(name){const text=document.querySelector('textarea').value; const a=document.createElement('a');a.href=URL.createObjectURL(new Blob([text],{type:'application/octet-stream'}));a.download=name;a.click();document.querySelector('output').innerText=text.length+' characters';}</script>"""
  self.send_response(200);self.send_header('Content-Type','text/html; charset=utf-8');self.send_header('Content-Length',str(len(page)));self.end_headers(); self.wfile.write(page)
server=HTTPServer(('127.0.0.1',0),View);server.timeout=105
print('http://127.0.0.1:%d/paper'%server.server_port,flush=True)
server.handle_request()